// Six queens. Prefix mode enforces independence. The default tail allows attacks. --bands requires independence.
// C++17. Column and row indices start at zero. No reliance on a solver.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Bits = array<unsigned long long,35>;  // 47*47 <= 35*64
struct Check {
    int n, words, limit;
    bool prefix, independent;
    vector<Bits> shadow;
    vector<int> chosen;
    long long nodes=0;
    vector<vector<int>> hits;
    Check(int n_,int b,bool band=false): n(n_),words((n*n+63)/64),limit(b),prefix(n<21),independent(prefix || band),shadow(n*n,Bits{}){
        if(n<6 || n>47) throw invalid_argument("board outside checked range");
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
            if(6*g<=limit) continue;
            vector<int> tail;
            for(int t=0;t<n*n;++t){
                if(t==p || (independent && ((shadow[p][t/64]>>(t%64))&1))) continue;
                int h=gain(empty,t);
                if(h<=g && 5*g+h>limit) tail.push_back(t);
            }
            chosen={p};
            search(shadow[p],limit-g,tail,5);
            if(prefix && !hits.empty()) return;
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
                if(prefix) return;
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
                if(independent && ((shadow[p][t/64]>>(t%64))&1)) continue;
                next.push_back(t);
            }
            if(int(next.size())<r-1) continue;
            Bits more=C;
            for(int j=0;j<words;++j) more[j]|=shadow[p][j];
            chosen.push_back(p);
            search(more,d-g,next,r-1);
            chosen.pop_back();
            if(prefix && !hits.empty()) return;
        }
        return;
    }
};
int main(int argc, char** argv){
    bool band=argc==2 && string(argv[1])=="--bands";
    if(argc>1 && !band) return 2;
    if(!band){
        // Find each independent maximum by binary search. No OEIS input.
        for(int n=6;n<=20;++n){
            int lo=0, hi=n*n+1;
            vector<int> witness;
            while(hi-lo>1){
                int mid=(lo+hi)/2;
                Check ask(n,mid-1);
                ask.root();
                if(!ask.hits.empty()){
                    lo=mid;
                    witness=ask.hits.front();
                }else hi=mid;
            }
            if(witness.size()!=6) return 1;
            cout<<n<<" "<<lo;
            for(int p:witness) cout<<" "<<p/n-(n-1)/2<<","<<p%n-(n-1)/2;
            cout<<endl;
        }
    }
    // For 21 use the higher, exceptional value. For all larger sides,
    // collect every placement at or above the target. In band mode only,
    // the target is two below the maximum and we impose independence.
    // Equal first-queen gains can yield equivalent records.
    for(int n=21;n<=(band?35:47);++n){
        int target=24*n-158+(n==21)-(band?2:0);
        Check check(n,target-1,band);
        check.root();
        cout<<n<<" "<<target<<" "<<check.nodes<<" "<<check.hits.size()<<endl;
        for(auto& hit:check.hits){
            cout<<"positions";
            for(int p:hit) cout<<" "<<p/n-(n-1)/2<<","<<p%n-(n-1)/2;
            cout<<endl;
        }
    }
}
