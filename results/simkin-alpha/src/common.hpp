#pragma once
#ifdef NDEBUG
#error Keep runtime checks enabled
#endif
#include <gmpxx.h>
#include <omp.h>
#include <vector>
#include <cmath>
#include <numeric>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <sstream>
#include <filesystem>
#include <string>
#include <stdexcept>
#include <cassert>
#include <iomanip>
#include <utility>
using namespace std;
using Z=mpz_class;
using Q=mpq_class;
using F=mpf_class;
using V=vector<Z>;
using Rule=vector<pair<Z,Z>>;
void require(bool ok,const char* why){if(!ok) throw runtime_error(why);}
int bits(const Z& v){return mpz_sizeinbase(v.get_mpz_t(),2);}
Z fd(const Z& a,const Z& b){
    Z z; mpz_fdiv_q(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t()); return z;
}
Q frac(const Z& a,const Z& b){
    require(b>0,"invalid denominator");Q q(a,b);q.canonicalize();return q;
}
Z floorQ(const Q& q){return fd(q.get_num(),q.get_den());}
Z choose(int n,int j){Z z;mpz_bin_uiui(z.get_mpz_t(),n,j);return z;}
struct Profile {
    int m,k;
    Z D;
    vector<V> c;
    void write(const string& path) const {
        require(!filesystem::exists(path),"refusing to overwrite witness");
        ofstream s(path);s.exceptions(ios::badbit|ios::failbit);
        s<<D<<" "<<m<<"\n";
        for(auto& row:c)for(int j=0;j<=k;++j)s<<row[j]<<(j==k?'\n':' ');
        s.close();
    }
};
Profile read_profile(const string& path){
    ifstream in(path); string line,extra; Profile p{};
    require(bool(getline(in,line)),"cannot open witness");
    istringstream h(line);
    require(bool(h>>p.D>>p.m)&&!(h>>extra)&&p.m>0&&p.m<=256&&p.D>0&&
        bits(p.D)<=609&&mpz_popcount(p.D.get_mpz_t())==1,"unsupported header");
    for(int r=0;r<3*p.m;r++){
        require(bool(getline(in,line)),"short witness");
        istringstream s(line);V row;string a;
        while(s>>a){Z v(a,10);require(bits(v)<1024&&row.size()<65,"coefficient limit");row.push_back(v);}
        if(!r)p.k=int(row.size())-1;
        require(p.k>=1&&int(row.size())==p.k+1,"use equal lengths with zeros");
        p.c.push_back(move(row));
    }
    require(!(in>>extra),"extra data");return p;
}
// Newton proposals only. The verifier checks the resulting integers from scratch.
Z nearest(const F& x){return Z(x+(x<0?-0.5:0.5));}
Rule gauss(int n,int B){
    mpf_set_default_prec(B+96);
    F S=Z(1)<<B;
    Rule result;
    for(int i=1;i<=n;++i){
        F x=-cos(acos(-1.)*(i-0.25)/(n+0.5)),slope;
        for(int it=0;it<10;it++){
            F a=0,b=1;
            for(int j=1;j<=n;j++){
                F t=((2*j-1)*x*b-(j-1)*a)/j; a=b;b=t;
            }
            slope=n*(a-x*b)/(1-x*x);
            x-=b/slope;
        }
        result.emplace_back(nearest((1+x)*S/2),nearest(S/((1-x*x)*slope*slope)));
    }
    return result;
}
