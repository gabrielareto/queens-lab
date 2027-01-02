#pragma once
#include "common.hpp"
// Heuristic collocation only. Reuses the piece indexing of old/fast.cpp.
namespace fit {
int m,n,B,N;
Z S;
vector<Z> gauss,wt,grid,C;
inline double dbl(const Z& x){return ldexp(x.get_d(),-B);}
struct Sample{
 Z v; vector<double> T;
 void make(int j,const Z& z,bool deriv){
   const Z *c=&C[n*j]; Z x=2*z-S, xx=2*x, a=0,b=0,t;
   for(int k=n-1;k>=1;k--){ t=((a*xx)>>B)-b+c[k]; swap(b,a);swap(a,t);}
   v=c[0]+((a*x)>>B)-b;
   if(deriv){double d=dbl(x); T.resize(n);T[0]=1;T[1]=d;
     for(int k=2;k<n;k++) T[k]=2*d*T[k-1]-T[k-2];}
 }
 void add(double* r,double a){
   for(int k=0;k<n;k++)r[k]+=a*T[k];
 }
};
void eval(double* J,double* out){
 int nx=grid.size();bool der=J!=nullptr;
 #pragma omp parallel for schedule(dynamic)
 for(int z=0;z<nx*2;z++){
   int f=z/nx, k=z%nx, b=1+f,M=m*b,L=f?m:2*m,base=f?m:0,other=f?0:m;
   Z x=grid[k];vector<Z> cuts={0,x,S-x,S};sort(cuts.begin(),cuts.end());
   vector<Z> sums(M); vector<Sample> a(M),q(M),plus(L*b),minus(L*b),rev(L*b);
   for(int i=0;i<M;i++)a[i].make(base+i,x,der);
   for(int h=0;h<3;h++){
     Z len=cuts[h+1]-cuts[h]; if(len==0)continue;
     for(int g=0;g<N;g++){
       Z y=cuts[h]+((len*gauss[g])>>B), w=(len*wt[g])>>B;
       int up=(x+y>=S), down=(x<y);
       Z u=x+y-up*S,v=x-y+down*S;
       for(int j=0;j<M;j++) q[j].make(base+j,y,der);
       for(int j=0;j<b*L;j++){
         plus[j].make(other+j/b,(u+(j%b)*S)/b,der);
         minus[j].make(other+j/b,(v+(j%b)*S)/b,der);
         rev[j].make(other+j/b,(S-v+(j%b)*S)/b,der);
       }
       for(int i=0;i<M;i++){
         Z sub=0,t;double fac=der?dbl(a[i].v)*dbl(w)/M:0;
         double *row=der?J+((base+i)*nx+k)*3*m*n:nullptr;
         for(int j=0;j<(f?M-i-up:M);j++){
           int s=i+j+up, d=i-j-down; int l=d>=0?d:-1-d;
           Sample &p=plus[s], &r=(d>=0?minus[l]:rev[l]);
           t=q[j].v*p.v; sub+=t*r.v;
           if(der){
             double X=dbl(q[j].v),Y=dbl(p.v),Z0=dbl(r.v);
             q[j].add(row+(base+j)*n,fac*Y*Z0);
             p.add(row+(other+s/b)*n,fac*X*Z0);
             r.add(row+(other+l/b)*n,fac*X*Y);
           }
         }
         sums[i]+=w*sub;
       }
     }
   }
   for(int i=0;i<M;i++){
     Z integral=((sums[i]/M)>>(3*B))+f*S;
     Z e=((a[i].v*integral)>>B)-S;
     int idx=(base+i)*nx+k;
     out[idx]=dbl(e);
     if(der)a[i].add(J+idx*3*m*n+(base+i)*n,dbl(integral));
   }
 }
}
}
