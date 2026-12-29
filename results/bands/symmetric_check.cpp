// Generalized from queens-lab/results/six-queens/six.cpp for a second
// unrestricted search. ChatGPT, 29 Dec 2026. Invoke via compare_checks.py.
// Input rows: number of queens, side, inclusive target, separated by spaces.
// Output rows: number, side and coordinates of hits before symmetry expansion.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Bits = array<unsigned long long,40>;  // 49*49 <= 40*64
struct Check {
    int k, n, words, limit;
    vector<Bits> shadow;
    vector<int> chosen;
    long long nodes=0;
    vector<vector<int>> hits;
    Check(int arity,int side,int b): k(arity),n(side),words((n*n+63)/64),limit(b),shadow(n*n,Bits{}){
        for(int p=0;p<n*n;++p) for(int t=0;t<n*n;++t){
            int a=abs(p/n-t/n), c=abs(p%n-t%n);
            if(!a || !c || a==c) shadow[p][t/64] |= 1ULL<<(t%64);
        }
    }
    int gain(const Bits& C,int p)const{
        int g=0;
        for(int i=0;i<words;++i) g+=__builtin_popcountll(shadow[p][i]&~C[i]);
        return g;
    }
    // Choose a queen of largest single coverage in the configuration.
    // The dihedral group can move such a queen to 0<=x<=y<=(n-1)/2.
    void root(){
        Bits empty{};
        for(int x=(n-1)/2;x>=0;--x) for(int y=(n-1)/2;y>=x;--y){
            int p=x*n+y, g=gain(empty,p);
            if(k*g<=limit) continue;
            vector<int> tail;
            for(int t=0;t<n*n;++t){
                if(t==p) continue;
                int h=gain(empty,t);
                if(h<=g && (k-1)*g+h>limit) tail.push_back(t);
            }
            chosen={p};
            search(shadow[p],limit-g,tail,k-1);
        }
        return;
    }
    // Can r more distinct queens add strictly more than d squares to coverage C?
    void search(const Bits& C,int d,const vector<int>& free,int r){
        ++nodes;
        if(int(free.size())<r) return;
        if(r==1){
            for(int p:free) if(gain(C,p)>d){
                auto hit=chosen;
                hit.push_back(p);
                hits.push_back(hit);
            }
            return;
        }
        vector<pair<int,int>> ranked;
        ranked.reserve(free.size());
        for(int p:free) ranked.emplace_back(gain(C,p),p);
        sort(ranked.rbegin(),ranked.rend());
        vector<int> next;
        next.reserve(ranked.size());
        for(int i=0;i+r<=int(ranked.size());++i){
            auto [g,p]=ranked[i];
            int top=0;
            for(int j=0;j<r;++j) top+=ranked[i+j].first;
            if(top<=d) break;
            next.clear();
            for(int j=i+1;j<int(ranked.size());++j){
                auto [h,t]=ranked[j];
                if((r-1)*g+h<=d) break;
                next.push_back(t);
            }
            if(int(next.size())<r-1) continue;
            Bits more=C;
            for(int j=0;j<words;++j) more[j]|=shadow[p][j];
            chosen.push_back(p);
            search(more,d-g,next,r-1);
            chosen.pop_back();
        }
        return;
    }
};
int main(){
    int k,n,target;
    while(cin>>k>>n>>target){
        if((k!=5 && k!=6) || n<k || n>49 || target<1 || target>n*n) return 2;
        Check check(k,n,target-1);
        check.root();
        for(auto& hit:check.hits){
            cout<<k<<" "<<n;
            for(int p:hit) cout<<" "<<p/n-(n-1)/2<<","<<p%n-(n-1)/2;
            cout<<"\n";
        }
    }
    return cin.eof()?0:2;
}
