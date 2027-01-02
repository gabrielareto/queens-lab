#include "verify.hpp"
#include <random>
using namespace verify;
int main(int argc,char** argv){
    omp_set_num_threads(2);
    if(argc==3){
        auto p=read_profile(argv[1]);int B=stoi(argv[2]);
        auto r=enclose(p,B);Q w=r.hi-r.lo;
        cout<<w.get_d()<<"\n"<<r.lo<<" "<<r.hi<<"\n";
        return 0;
    }
    const int B=224;
    mt19937 gen(20270102);
    int total=0,bad=0;
    for(int k:{1,2,5,8}){
        auto X=gauss(4*k+2,B),Y=gauss((3*k+2)/2,B);
        for(int i:{0,1}){
            Rule rule=i?Y:X;int d=i?3*k:8*k+2;
            test_rule(rule,d,B);rule[0].second+=Z(1)<<(B-60);
            bool rejected=false;
            try{test_rule(rule,d,B);}catch(const runtime_error&){rejected=true;}
            assert(rejected);bad++;
        }
        for(int m:{1,2,3,5})for(int trial:{0,1,2}){
            Profile p{m,k,Z(4096),vector<V>(3*m,V(k+1))};
            for(auto& c:p.c){
                c[0]=3000+gen()%2000;
                for(int j=1;j<=k;j++)c[j]=trial?int(gen()%201)-100:0;
                bernstein(c,p.D);
            }
            if(argc==2){
                cout<<m<<" "<<k<<" "<<B<<" "<<p.D<<"\n";
                for(auto& c:p.c)for(int j=0;j<=k;j++)cout<<c[j]<<(j==k?'\n':' ');
            }
            for(int f:{0,1}){
                Moment a=moments(p,B,X,Y,f);
                if(argc==2)cout<<a.mean<<" "<<a.square<<"\n";
                assert(a.square>0&&a.sup>0);
            }
            total++;
        }
    }
    if(argc==2)return 0;
    cout<<total<<" profiles evaluated. "<<bad<<" corrupted rules rejected.\n";
    auto p=read_profile("data/seed.txt");
    auto a=enclose(p,272,false),b=enclose(p,272,true);
    assert(max(a.lo,b.lo)<min(a.hi,b.hi));
    assert(floorQ(a.lo)==1);
    auto broken=p;
    broken.c[0][0]*=-1;
    bool caught=false;
    try{enclose(broken,272);}catch(const runtime_error&){caught=true;}
    assert(caught);
    cout<<"Full and reduced checks overlap. Corrupted witness rejected.\n";
}
