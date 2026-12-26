// Second check for the finite bases. C++17, GNU or Clang popcount.
// No OEIS input, proposed upper bound or pattern. Scope 2..5 queens, n<=20.
// Row-major prefixes, explicit rays, then maximize over the last two queens.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>

using Bits = std::array<unsigned long long,7>;  // 448 >= 20^2
void mark(Bits& s,int i){ s[i/64] |= 1ULL<<(i%64); }
bool set(const Bits& s,int i){ return (s[i/64]>>(i%64)) & 1; }
Bits joined(Bits a,const Bits& b){
    for(int w=0;w<7;++w) a[w] |= b[w];
    return a;
}
int size(const Bits& s){
    int a=0;
    for(auto w:s) a+=__builtin_popcountll(w);
    return a;
}

struct Board {
    int n, best=0;
    Bits rays[400]{};
    explicit Board(int side): n(side){
        for(int p=0;p<n*n;++p){
            mark(rays[p],p);
            for(int dx=-1;dx<=1;++dx) for(int dy=-1;dy<=1;++dy){
                if(!dx && !dy) continue;
                int x=p/n+dx, y=p%n+dy;
                while(x>=0 && x<n && y>=0 && y<n){
                    mark(rays[p],n*x+y);
                    x+=dx;
                    y+=dy;
                }
            }
        }
    }
    void last_pair(const Bits& covered,const std::vector<int>& free){
        const int base=size(covered);
        int gain[400], high=0;
        for(int p:free){
            gain[p]=size(joined(covered,rays[p]))-base;
            high=std::max(high,gain[p]);
        }
        if(base+2*high<=best) return;
        for(int p:free){
            if(base+gain[p]+high<=best) continue;
            const auto one=joined(covered,rays[p]);
            for(int q:free) if(q>p && base+gain[p]+gain[q]>best && !set(rays[p],q))
                best=std::max(best,size(joined(one,rays[q])));
        }
    }
    void prefix(const Bits& taken,const std::vector<int>& free,int left){
        if(int(free.size())<left) return;
        if(left==2) { last_pair(taken,free); return; }
        for(int p:free){
            std::vector<int> after;
            for(int q:free) if(q>p && !set(rays[p],q)) after.push_back(q);
            prefix(joined(taken,rays[p]),after,left-1);
        }
    }
    int solve(int k){
        best=0;
        if(k==2) {
            std::vector<int> free;
            for(int i=0;i<n*n;++i) free.push_back(i);
            last_pair(Bits{},free);
        } else {
            // Map a queen nearest an edge to row x, then use vertical reflection.
            for(int x=0;2*x<n;++x) for(int y=x;2*y<n;++y){
                const int p=x*n+y;
                std::vector<int> free;
                for(int r=x+1;r<n-x;++r) for(int c=x;c<n-x;++c) {
                    int q=r*n+c;
                    if(!set(rays[p],q)) free.push_back(q);
                }
                prefix(rays[p],free,k-1);
            }
        }
        return best;
    }
};
int main(){
    std::cout << "k,n,maximum\n";
    for(int n=4;n<=20;++n){
        Board board(n);
        for(int k=2;k<=std::min(n,5);++k){
            if(k<5 && n>16) continue;
            std::cout<<k<<','<<n<<','<<board.solve(k)<<std::endl;
        }
    }
}
