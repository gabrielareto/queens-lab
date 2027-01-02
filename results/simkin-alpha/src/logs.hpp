#pragma once
#include "common.hpp"
// Local log integrals, integer version of logcert/Prueba.md.
using Bounds=pair<Q,Q>;
struct LogBounds{
    int M;
    Z S,l2,u2;
    explicit LogBounds(int B):M(B/2+1),S(Z(1)<<B) {
        tie(l2,u2)=log12(2,1);
    }
    pair<Z,Z> log12(const Z& a,const Z& b)const{
        assert(b<=a&&a<=2*b);
        if(a==b)return {0,0};
        Z u=a-b,v=a+b,w=S*u/v,sum=0;
        u*=u;v*=v;
        for(int j=0;j<M;j++){
            sum+=2*w/(2*j+1);w=w*u/v;
        }
        return {sum,sum+4*M+1};
    }
    V split(const V& p,int sign)const{
        int k=int(p.size())-1;
        V a(k+1);
        for(int i=0;i<=k;i++) {
            Z t=p[i]<<(k-i);
            for(int j=i;j>=0;j--){a[j]+=t*choose(i,j); t*=sign;}
        }
        return a;
    }
    Bounds cell(const V& p,const Z& den,int depth)const{
        int k=int(p.size())-1;
        require(p[0]>0 && depth<=28,"log subdivision failed");
        Z tail=0;
        for(int j=1;j<=k;j++)tail+=abs(p[j])<<(2*j);
        if(2*tail>p[0]){
            auto l=cell(split(p,-1),den<<k,depth+1);
            auto r=cell(split(p,1),den<<k,depth+1);
            return {(l.first+r.first)/2,(l.second+r.second)/2};
        }
        int e=bits(p[0])-bits(den);
        Z a=p[0],b=den;
        if(e>=0)b<<=e;else a<<=-e;
        if(a<b){a*=2;e--;}
        auto [lo,hi]=log12(a,b);
        lo+=e*(e>=0?l2:u2);hi+=e*(e>=0?u2:l2);
        V d(M+1);Z sum=0;
        for(int i=1;i<=M;++i){
            Z v=0;
            if(i<=k)v=S*i*p[i];
            for(int j=1;j<=min(i-1,k);j++)v-=p[j]*d[i-j];
            Z c=fd(v,i*p[0]);d[i]=i*c;
            if(i%2==0)sum+=fd(c,i+1);
        }
        int err=3*(M/2)+1;
        return {frac(lo+sum-err,S),frac(hi+sum+err,S)};
    }
    Bounds operator()(const V& c,const Z& D)const{
        return cell(split(c,1),D<<(c.size()-1),0);
    }
};
