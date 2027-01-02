#pragma once
#include "collocation.hpp"
namespace fit {
using Dv=vector<double>;
// Per-thread work is O(m+n). No table indexed by two degrees of freedom.
// Coordinates and Gauss weights use the same integer partition as eval.
struct Pair {double v,d;};
struct Frozen {
    Dv c;
    void freeze(){
        c.resize(C.size());
        for(size_t j=0;j<C.size();j++) c[j]=dbl(C[j]);
    }
    void sample(int base,int count,const Z& z,const Dv& dir,
                Pair* out,int stride,Dv& T)const{
        const double x=dbl(2*z-S);
        T[0]=1; T[1]=x;
        for(int j=2;j<n;j++) T[j]=2*x*T[j-1]-T[j-2];
        for(int i=0;i<count;i++){
            const double *a=c.data()+(base+i)*n,*b=dir.data()+(base+i)*n;
            double v=0,d=0;
            #pragma omp simd reduction(+:v,d)
            for(int j=0;j<n;j++){v+=a[j]*T[j]; d+=b[j]*T[j];}
            out[i*stride]={v,d};
        }
    }
    Dv apply(const Dv& dir)const{
        const int nx=grid.size();
        require(nx==n && c.size()==dir.size() && dir.size()==size_t(3*m*n),"bad Jv layout");
        Dv out(dir.size());
        #pragma omp parallel for schedule(dynamic)
        for(int idx=0;idx<2*nx;idx++){
            int f=idx/nx,k=idx%nx,b=1+f,M=m*b,L=f?m:2*m,base=f?m:0,other=f?0:m;
            const Z x=grid[k];
            V cuts={0,x,S-x,S};sort(cuts.begin(),cuts.end());
            Dv T(n);
            vector<Pair> a(M),q(M),plus(L*b),minus(L*b),rev(L*b),sum(M);
            sample(base,M,x,dir,a.data(),1,T);
            for(int h=0;h<3;h++){
                Z len=cuts[h+1]-cuts[h];if(!len)continue;
                for(int g=0;g<N;g++){
                    Z y=cuts[h]+((len*gauss[g])>>B);
                    const double mass=dbl((len*wt[g])>>B)/M;
                    const int up=(x+y>=S),down=(x<y);
                    Z u=x+y-up*S,v=x-y+down*S;
                    sample(base,M,y,dir,q.data(),1,T);
                    for(int t=0;t<b;t++){
                        sample(other,L,(u+t*S)/b,dir,plus.data()+t,b,T);
                        sample(other,m,(v+t*S)/b,dir,minus.data()+t,b,T);
                        sample(other,m,(S-v+t*S)/b,dir,rev.data()+t,b,T);
                    }
                    for(int i=0;i<M;i++){
                        double sv=0,sd=0;
                        const int count=f?M-i-up:M;
                        for(int j=0;j<count;j++){
                            const int d=i-j-down;
                            const Pair p=plus[i+j+up],r=d>=0?minus[d]:rev[-1-d];
                            const double v0=q[j].v*p.v;
                            sv+=v0*r.v;
                            sd+=(q[j].d*p.v+q[j].v*p.d)*r.v+v0*r.d;
                        }
                        sum[i].v+=sv*mass;sum[i].d+=sd*mass;
                    }
                }
            }
            for(int i=0;i<M;i++)out[(base+i)*nx+k]=a[i].d*(f+sum[i].v)+a[i].v*sum[i].d;
        }
        return out;
    }
};
// Budget for double arrays of the linear solver. This excludes the separate
// multiprecision residuals, stack, runtime, GMP allocator and verification.
long long workspace(int panels,int degree,int threads){
    const long long z=degree+1,dim=3LL*panels*z;
    return 8*(48*dim+z*z+threads*(64LL*panels+z)+2048);
}
}
