#pragma once
#include "solve.hpp"
#include "verify.hpp"
namespace fit {
struct Budget : runtime_error { using runtime_error::runtime_error; };
struct Policy {string mode="auto"; int gmres=28,cap=384;};
struct Candidate {Profile p;double row,diag;};
Z chebRoot(const Z& t) {
    Z x=2*t-S,a=1,b=x;
    for(int j=2;j<=n;j++){Z c=2*x*b-S*S*a; a=b;b=c;}
    return b;
}
// Embed the exact restart polynomial. No floating point interpolation error is
// charged to a correction. Only a single dyadic split is needed per generation.
Profile lift(const Profile& p){
    require((p.m==m || 2*p.m==m)&&p.k<n,"incompatible restart");
    Profile r{m,n-1,S,vector<V>(3*m,V(n))};
    const int d=(p.m!=m);
    const Z D=p.D<<(d*p.k);
    require(S%D==0,"not enough bits for exact restart");
    for(int i=0;i<3*m;i++){
        auto& row=p.c[i>>d];
        for(int j=0;j<=p.k;j++){
            Z u=(row[j]*(S/D))<<(d*(p.k-j));
            if(d && i%2)for(int l=0;l<=j;l++)r.c[i][l]+=u*choose(j,l);
            else r.c[i][j]+=u;
        }
    }
    return r;
}
struct Reading {
    V raw;
    Q lo,hi;
    Dv floating() const {Dv out;out.reserve(raw.size());for(auto& x:raw)out.push_back(dbl(x));return out;}
};
struct GridCheck {
    Rule X,Y;
    Q pad;
    GridCheck(){
        Z prev=S;
        require(int(grid.size())==n&&n<=65,"invalid root count");
        for(const auto& x:grid){
            bool centre=(2*x==S);
            require(x-1>0&&x+1<prev&&chebRoot(x-1)*chebRoot(x+1)<0&&
                (2*(x+1)<S||2*(x-1)>S||(centre&&n%2)),"root isolation failed");
            X.emplace_back((2*x)%S,2*x>=S?1:0);
            prev=x-1;
        }
        Y=::gauss(N,B);
        verify::test_rule(Y,3*(n-1),B);
        pad=frac(Z(1)<<52,S); // includes final floor of the signed samples
    }
    Reading read(const Profile& p)const {
        require(p.m==m&&p.k==n-1&&p.D==S,"profile layout mismatch");
        for(const auto& row:p.c){
            auto [l,h]=verify::bernstein(row,S);
            require(l>=Q(1,16)&&h<=8,"profile outside correction domain");
        }
        Reading r;r.raw.resize(3*m*n);
        Q v=0;
        for(int f:{0,1})v=max(v,verify::moments<true>(p,B,X,Y,f,&r.raw).sup);
        r.lo=v-pad;r.hi=v+pad;
        return r;
    }
};
Q abs_limit(int j){
    Z v;mpz_ui_pow_ui(v.get_mpz_t(),10,31);return frac(1,v<<j);
}
Q allowed(int j,const Q& lower){
    if(lower<=0)return 0;
    Q rel=lower/4096;return min(abs_limit(j),rel);
}
Q radius(const V& d){
    Z a=0;
    for(size_t h=0;h<d.size();h+=n){
        Z b=0;
        for(int j=0;j<n;j++)b+=abs(d[h+j]);
        a=max(a,b);
    }
    return frac(a,S);
}
// C stores proposal coefficients. Corrections are checked in the exact power
// basis. No modification of the accepted profile occurs until the test passes.
Profile add(const Profile& p,const V& delta){
    V old=C; C=delta;auto u=save();C.swap(old);
    for(int h=0;h<3*m;h++)for(int j=0;j<n;j++)u.c[h][j]+=p.c[h][j];
    return u;
}
V dyadic(const Dv& x){
    if(!(peak(x)<1.))throw Budget("unstable proposal");
    V d(x.size());
    for(size_t i=0;i<x.size();i++)d[i]=Z(round(ldexp(-x[i],B)));
    return d;
}
struct Trial {Profile p;Reading b;V d;Q defect;};
struct Gate {
    const GridCheck& check;
    const Profile& p;
    const Profile& frozen;
    Q drift,tau;
    Trial test(V d) const{
        Q a=radius(d);
        auto u=add(p,d);
        auto r=check.read(u);
        Q defect=r.hi+768*a*(drift+a/2);
        return {move(u),move(r),move(d),defect};
    }
    bool pass(const Trial& t,const char* method,int it)const {
        bool ok=tau>0&&t.defect<=tau;
        cerr<<"  test="<<method<<" inner="<<it<<" frozen_bound="<<t.defect.get_d()
            <<" mixed_limit="<<tau.get_d()<<" accepted="<<ok<<"\n";
        return ok;
    }
};
// Floating Richardson proposals. Recompute the full linear residual in each
// iteration. The stopping estimate only schedules a rational test.
Trial richardson(const Solver& s,const Reading& b,const Gate& gate,int cap,int& used){
    Dv rhs=b.floating(),x(s.dim),r=rhs;
    double threshold=gate.tau.get_d()/4;
    for(int i=1;i<=cap;i++){
        auto y=s.pre(r);
        for(int h=0;h<s.dim;h++)x[h]+=0.25*y[h];
        auto a=s.jac.apply(x);
        for(int h=0;h<s.dim;h++)r[h]=rhs[h]-a[h];
        if(peak(r)<=threshold||i==cap){
            used=i;return gate.test(dyadic(x));
        }
    }
    throw Budget("reserve exhausted");
}
#include "directed.inc"
Candidate generate(const Profile& seed,int panels,int degree,int prec,int target,int level,const Policy& policy){
    require(panels>=seed.m&&panels<=256&&degree>=1&&degree<=64&&prec>=192&&prec<=512,
            "unsupported generator options");
    m=panels;n=degree+1;B=prec;N=(3*n-1)/2;S=Z(1)<<B;
    gauss.clear();wt.clear();
    for(auto& [x,w] : ::gauss(N,B)){gauss.push_back(x);wt.push_back(w);}
    double tol=max(ldexp(5e5,-B),pow(10.,-0.5*target-7));
    Profile p=lift(seed);
    {
        Solver s(seed);
        GridCheck check;
        const Profile frozen=p;auto initial=check.read(p),b=initial;
        // Preconditioner approximates 1/D = s/(1+E(s)) at the frozen nodes.
        for(int h=0;h<s.dim;h++)s.scale[h]/=1+dbl(initial.raw[h]);
        Q drift=0;
        for(int it=0;it<6;it++){
            cerr<<"  iteration="<<it<<" b_lower="<<b.lo.get_d()<<" b_upper="<<b.hi.get_d()<<"\n";
            if(b.hi.get_d()<tol)break; // move on to the separate interval test
            Gate gate{check,p,frozen,drift,allowed(level,b.lo)};
            if(gate.tau<=0)throw Budget("node uncertainty overlaps zero");
            Trial t;bool ok=false;
            if(policy.mode=="auto"){
                try {
                    auto x=s.solve(b.floating(),policy.gmres);
                    t=gate.test(dyadic(x));ok=gate.pass(t,"gmres",0);
                }catch(const runtime_error& e){cerr<<"  proposal_rejected="<<e.what()<<"\n";}
            }
            int cap=min(policy.cap,240*(level+132)),used=0;
            if(!ok&&policy.mode!="directed"&&cap>0){
                cerr<<"  fallback=richardson start=zero cap="<<cap<<"\n";
                try{
                    t=richardson(s,b,gate,cap,used);
                    ok=gate.pass(t,"richardson",used);
                }catch(const runtime_error& e){cerr<<"  proposal_rejected="<<e.what()<<"\n";}
            }
            if(!ok&&used<cap){
                cerr<<"  fallback=directed start=zero cap="<<cap-used<<"\n";
                t=directed(initial,b,gate,cap-used);
                ok=true;
            }
            if(!ok)throw Budget("mixed defect threshold not attained within reserve");
            drift+=radius(t.d);
            for(int j=0;j<s.dim;j++)C[j]+=t.d[j];
            p=move(t.p);b=move(t.b);
        }
    }
    nodes(n+1,false);
    Dv err(3*m*(n+1));
    eval(nullptr,err.data());
    int split=m*(n+1);
    double r=peak(Dv(err.begin(),err.begin()+split)),d=peak(Dv(err.begin()+split,err.end()));
    cerr<<"  extra_row="<<r<<" extra_diag="<<d<<"\n";
    return {move(p),r,d};
}
}
