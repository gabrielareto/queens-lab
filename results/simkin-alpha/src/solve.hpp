#pragma once
#include "action.hpp"
namespace fit {

// Machin formula and Taylor series. Only needed to propose witnesses.
F atan_inv(int a){
    F x=F(1)/a,t=x,sum=0;
    for(int j=0;j<B/3+30;j++){sum+=t/(2*j+1);t/=-a*a;}
    return sum;
}
F cosine(F x){
    F v=1,s=v;
    for(int j=1;j<=B/5+32;j++){v*=-x*x;v/=(2*j-1)*(2*j);s+=v;}
    return s;
}
vector<V> nodes(int count,bool matrix){
    F pi=16*atan_inv(5)-4*atan_inv(239);
    vector<V> mat(matrix?count:0,V(count));
    grid.resize(count);
    for(int i=0;i<count;i++){
        F x=cosine(pi*(2*i+1)/(2*count));
        grid[i]=nearest((1+x)*S/2);
        if(matrix){
            F a=1,b=x;
            for(int j=0;j<count;j++){
                mat[j][i]=nearest(a*S);
                F t=2*x*b-a;a=b;b=t;
            }
        }
    }
    return mat;
}
Profile save(){
    Profile p{m,n-1,S,vector<V>(3*m,V(n))};
    V a={1},b={-1,2};
    for(int j=0;j<n;j++){
        for(int i=0;i<3*m;i++)for(int k=0;k<=j;k++)p.c[i][k]+=C[i*n+j]*a[k];
        V t(b.size()+1);
        for(size_t h=0;h<b.size();h++){t[h]-=2*b[h];t[h+1]+=4*b[h];}
        for(size_t h=0;h<a.size();h++)t[h]-=a[h];
        a.swap(b);b.swap(t);
    }
    return p;
}
double dot(const Dv& x,const Dv& y){
    double s=0; for(size_t i=0;i<x.size();i++)s+=x[i]*y[i]; return s;
}
double peak(const Dv& x){
    double v=0;
    for(double z:x){require(isfinite(z),"non-finite residual");v=max(v,abs(z));}
    return v;
}
// Right-preconditioned GMRES. Block transform inverts the pointwise part
// of the Jacobian approximately. Only the posterior verifier is trusted.
struct Solver{
    int dim;
    Frozen jac;
    Dv scale,transform;
    explicit Solver(const Profile& p):dim(3*m*n),scale(dim),transform(n*n){
        auto mat=nodes(n,true);
        C.resize(dim);
        for(int j=0;j<n;j++)for(int i=0;i<n;i++)
            transform[j*n+i]=dbl(mat[j][i])*(j?2:1)/n;
        for(int panel=0;panel<3*m;panel++){
            V y(n);
            for(int i=0;i<n;i++){
                Z pos=((2*S*panel+S+mat[1][i])*p.m)/(2*m),h=pos>>B,t=pos%S;
                const V& c=p.c.at(h.get_ui());
                Z a=0;
                for(int j=p.k;j>=0;j--)a=c[j]+((a*t)>>B);
                y[i]=fd(a*S,p.D);
                scale[panel*n+i]=dbl(y[i]);
            }
            for(int j=0;j<n;j++){
                Z z=0;
                for(int i=0;i<n;i++)z+=mat[j][i]*y[i];
                C[panel*n+j]=fd((z>>B)*(j?2:1),n);
            }
        }
        jac.freeze();
    }
    Dv pre(const Dv& rhs) const{
        Dv v(dim);
        for(int h=0;h<dim;h+=n)for(int j=0;j<n;j++){
            double s=0;
            for(int i=0;i<n;i++)s+=transform[j*n+i]*scale[h+i]*rhs[h+i];
            v[h+j]=s;
        }
        return v;
    }
    Dv solve(Dv rhs,int limit=28)const{
        constexpr int cap=28;
        double H[cap+1][cap]={},cs[cap]={},sn[cap]={},g[cap+1]={};
        double beta=sqrt(dot(rhs,rhs));
        require(beta>0&&isfinite(beta),"ill-scaled initial error");
        g[0]=beta;
        for(auto& x:rhs)x/=beta;
        vector<Dv> basis{rhs};
        int r=0;
        for(int j=0;j<limit;j++){
            Dv w=jac.apply(pre(basis[j]));
            for(int pass=0;pass<2;pass++)for(int i=0;i<=j;i++){
                double z=dot(basis[i],w);H[i][j]+=z;
                for(int h=0;h<dim;h++)w[h]-=z*basis[i][h];
            }
            double next=sqrt(dot(w,w));H[j+1][j]=next;
            for(int i=0;i<j;i++){
                double a=H[i][j],b=H[i+1][j];
                H[i][j]=cs[i]*a+sn[i]*b;H[i+1][j]=-sn[i]*a+cs[i]*b;
            }
            double norm=hypot(H[j][j],next);
            require(isfinite(norm)&&norm>0,"singular correction");
            cs[j]=H[j][j]/norm;sn[j]=next/norm;H[j][j]=norm;
            g[j+1]=-sn[j]*g[j];g[j]*=cs[j];r=j+1;
            if(abs(g[j+1])<=1.e-14*beta || next==0)break;
            for(auto& x:w)x/=next;
            basis.push_back(move(w));
        }
        cerr<<"  gmres_steps="<<r<<" projected_relative="<<abs(g[r]/beta)<<"\n";
        Dv x(dim);
        for(int j=r-1;j>=0;j--){
            for(int k=j+1;k<r;k++)g[j]-=H[j][k]*g[k];
            g[j]/=H[j][j];
            for(int i=0;i<dim;i++)x[i]+=g[j]*basis[j][i];
        }
        return pre(x);
    }
};
}
