#pragma once
#include "degree.hpp"
namespace verify {
void test_rule(const Rule& r,int d,int B){
    Z S=Z(1)<<B,total=0;
    V a(d+1);
    for(auto& [x,w]:r){
        require(x>0 && x<S && w>0 && w<S,"bad quadrature nodes");
        total+=w;
        Z z=2*x-S,u=S,v=z;
        for(int j=0;j<=d;j++){
            a[j]+=w*u;
            Z t=((2*z*v)>>B)-u;
            u=v;v=t;
        }
    }
    require(total<2*S,"bad quadrature mass");
    for(int j=0;j<=d;j++){
        Q want=0;
        if(j%2==0)want=Q(1)/(1-j*j);
        require(abs(frac(a[j],S*S)-want)+frac(2*j*j,S)<=frac(1<<24,S),"bad quadrature moment");
    }
}
Bounds bernstein(const V& p,const Z& D){
    int k=int(p.size())-1;
    Q lo=9,hi=-1;vector<Q> c;
    for(int j=0;j<=k;j++) c.push_back(frac(p[j],D*choose(k,j)));
    for(int i=0;i<=k;i++){
        Q b=0;
        for(int j=0;j<=i;j++)b+=c[j]*choose(i,j);
        lo=min(lo,b);hi=max(hi,b);
    }
    require(lo>0 && hi<=8,"Bernstein bound failed");
    return {lo,hi};
}
struct Moment {Q mean,square,sup;};
// Same integration partition and integer scales as proof/moments.cpp.
// Reuse each factor at each possible offset. No rounding of node positions.
// Nodal mode is used only by the correction audit. X holds local
// half-panel coordinates and flags instead of quadrature weights.
template<bool Nodal=false>
Moment moments(const Profile& P,int B,const Rule& X,const Rule& Y,int f,V* raw=nullptr) {
    const int m=P.m,k=P.k,M=(1+f)*m,base=f?m:0,other=f?0:m,L=f?m:2*m;
    const Z S=Z(1)<<B,U=4*S*S,den=U*M*(Z(1)<<(5*B)),add=f?Z(den/S):Z(0);
    vector<V> coeff=P.c;
    for(V& row:coeff)for(Z& v:row)v*=S/P.D;
    auto eval=[&](int j,const Z& t,Z& r) {
        assert(j>=0 && j<3*m && t>=0 && t<U);
        auto& c=coeff[j]; r=c[k];
        for(int l=k-1;l>=0;l--) {r*=t; r>>=(2*B+2);r+=c[l];}
        assert(r>0 && r<=9*S);
    };
    int nx=X.size();V first(2*nx),second(2*nx);
    #pragma omp parallel for schedule(dynamic)
    for(int z=0;z<2*nx;z++){
        int node=z%nx;
        if constexpr(Nodal)if(X[node].second!=z/nx)continue;
        Z x=(X[node].first+(z/nx)*S)*2*S;
        V cut={0,x,U-x,U};sort(cut.begin(),cut.end());
        V sum(M),ax(M),in(M),plus(L*(1+f)),minus(L*(1+f)),rev(L*(1+f));
        for(int i=0;i<M;i++)eval(base+i,x,ax[i]);
        for(int h=0;h<3;h++){
            Z len=cut[h+1]-cut[h]; if(!len)continue;
            assert(len%S==0);
            for(auto& [yg,wg]:Y){
                Z y=cut[h]+(len/S)*yg,w=len*wg;
                int up=(x+y>=U),down=(x<y);
                Z u=x+y-up*U,v=x-y+down*U;
                assert(v>0&&u>0&&u%(1+f)==0&&v%(1+f)==0);
                for(int j=0;j<M;j++)eval(base+j,y,in[j]);
                for(int j=0;j<L*(1+f);j++){
                    int t=other+j/(1+f);Z off=(j%(1+f))*U;
                    eval(t,(u+off)/(1+f),plus[j]);
                    if(j<M) {
                        eval(t,(v+off)/(1+f),minus[j]);
                        eval(t,(U-v+off)/(1+f),rev[j]);
                    }
                }
                Z tmp,sub;
                for(int i=0;i<M;i++){
                    sub=0;
                    for(int j=0;j<(f?M-i-up:M);j++){
                        int d=i-j-down;
                        tmp=in[j]*plus[i+j+up];
                        const Z& v0=d>=0?minus[d]:rev[-1-d];
                        mpz_addmul(sub.get_mpz_t(),tmp.get_mpz_t(),v0.get_mpz_t());
                    }
                    sum[i]+=w*sub;
                }
            }
        }
        Z a=0,b=0;
        for(int i=0;i<M;i++){
            Z e=ax[i]*(sum[i]+add)-den;
            if constexpr(Nodal) {
                first[z]=max(first[z],Z(abs(e)));
                if(raw)(*raw)[(base+i)*nx+node]=fd(e*S,den);
            }
            else {a+=e;b+=e*e;}
        }
        if constexpr(!Nodal){first[z]=a*X[node].second;second[z]=b*X[node].second;}
    }
    if constexpr(Nodal)return {0,0,frac(*max_element(first.begin(),first.end()),den)};
    Q E=frac(Z(1)<<70,S);
    Q mean=frac(accumulate(first.begin(),first.end(),Z(0)),den*2*M*S);
    Q square=frac(accumulate(second.begin(),second.end(),Z(0)),den*den*2*M*S)+E;
    require(square>=E && mean*mean<=2*square,"inconsistent moments");
    Z v=floorQ(square*2*M*(4*k+2)*(4*k+2)*S*S);
    return {mean,square,frac(sqrt(v)+1,S)};
}
struct Result {Q lo,hi,U,V,err,dual_upper,cell_min,slack_min,mean_abs;};
Result enclose(const Profile& p,int B,bool full=false) {
    int m=p.m,k=p.k;
    require(k>=1&&k<=64&&m>0&&m<=256&&B>=192&&B<=672&&
            bits(p.D)<=B+1&&((Z(1)<<B)%p.D)==0,"unsupported profile or working precision");
    Q A=8,H=8,mu=0;
    LogBounds logs(B);Q l=0,h=0;
    for(int i=0;i<3*m;++i){
        auto [a,b]=bernstein(p.c[i],p.D);
        if(i<m)A=min(A,a);
        else{
            H=min(H,a);
            for(int j=0;j<=k;j++)mu+=frac(p.c[i][j],p.D*(j+1)*2*m);
        }
        auto [x,y]=logs(p.c[i],p.D);
        require(y>=x,"invalid log integral");l+=x;h+=y;
    }
    auto o=orders(p,B,full);
    require(A>frac(k+1,Z(1)<<B)&&H>frac(k+1,Z(1)<<B),"insufficient Horner precision");
    auto X=gauss(o.dx/2+1,B),Y=gauss(o.dy/2+1,B);
    cerr<<"  verify_bits="<<B<<" nx="<<X.size()<<" ny="<<Y.size()
        <<" dx="<<o.dx<<" dy="<<o.dy<<" rho_x="<<o.rx<<" rho_y="<<o.ry<<"\n";
    test_rule(X,o.dx,B);test_rule(Y,o.dy,B);
    auto r=moments(p,B,X,Y,0),d=moments(p,B,X,Y,1);
    Q E=frac(Z(1)<<70,Z(1)<<B);
    require(abs(1+r.mean-2*(1+d.mean-mu))<=3*E,"mass identity failed");
    Q a=A*A*H*H-3*r.sup,b=H-d.sup-3*r.sup;
    require(a>0 && b>0,"repair failed");
    Q t=abs(r.mean)+E;
    Q C=Q(101,300)*r.square+202*(2*d.square+t*t);
    Q base=5-r.mean-4*mu,lo=base-E+2*l/m,hi=base+E+2*h/m+r.square/a+C/b;
    require(lo>1 && hi<2 && hi>lo,"invalid or very coarse enclosure");
    Q floor=2*E+2*(h-l)/m+E/a+E*(Q(101,300)+404+202*(2*abs(r.mean)+E))/b;
    return {lo,hi,r.square,d.square,floor,base+E+2*h/m,a,b,t};
}
}
