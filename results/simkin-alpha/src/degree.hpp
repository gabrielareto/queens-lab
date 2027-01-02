#pragma once
#include "logs.hpp"
namespace verify {
// d may be smaller than the exact polynomial degree. The proposed
// truncation is accepted by an integer inequality only. See Method.md.
struct Orders {int dx,dy,rx=0,ry=0;};
Orders orders(const Profile& p,int B,bool full){
    Orders o{8*p.k+2,3*p.k};
    if(full)return o;
    Z D=p.D<<p.k,S=Z(1)<<B;
    V a(p.k+1);
    LogBounds logs(B);
    for(const V& c:p.c){
        V t=logs.split(c,1);
        for(int j=0;j<=p.k;j++)a[j]=max(a[j],Z(abs(t[j])));
    }
    for(int R=2;R<=64;R++){
        int rho=2*R-1;
        Z num=0;
        for(int j=p.k;j>=0;j--)num=num*R+a[j];
        Z F=(num+D-1)/D; // bounds |A| and |H| on all affine images
        Z inner=F*F*F*F,outer=1+F+3*R*inner;
        auto shrink=[&](const Z& v,int& d,int& radius){
            Z lhs=6*v*S,rhs=Z(rho-1)<<32;
            for(int j=0;j<d;j++){
                if(lhs<=rhs){d=j;radius=rho;break;}
                rhs*=rho;
            }
        };
        shrink(inner,o.dy,o.ry);
        shrink(outer*outer,o.dx,o.rx);
    }
    return o;
}
}
