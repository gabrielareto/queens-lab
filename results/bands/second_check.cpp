// Fixed counts, all unrestricted placements within two of a proposed maximum.
// C++17 with GCC/Clang, no dependencies. No input files or symmetry reduction.
// This uses the same diminishing-returns fact as six.cpp, with a different
// generation rule, different order, and explicit rays. ChatGPT, 29 Dec 2026.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Ray = array<uint64_t,40>; // 40*64 >= 49*49
using Placement = vector<pair<int,int>>; // sorted, centred coordinates
using Family = set<Placement>;
struct Record {
    array<Family,3> level;
    array<int,3> attacking{};
    long long nodes=0;
    int radius=0;
};

int predicted(int k, int n) {
    if(k==5) {
        if(n<=11) return n*n;
        if(n==12) return 134;
        return 20*n-108+n%2;
    }
    const int prefix[]={165,186,209,231,255,277,301,323,347};
    return n<=21 ? prefix[n-13] : 24*n-158;
}
int centre_out(int n,int i) {
    return (n-1)/2+(i%2 ? (i+1)/2 : -i/2);
}

struct Audit {
    int k,n,nw,maximum;
    Record &out;
    vector<Ray> rays;
    int cells[7][2500], gain[7][2500];
    int draft[6];
    bool list;
    Audit(int q,int side,Record &rec,bool show):
        k(q), n(side), nw((n*n+63)/64), maximum(predicted(q,side)),
        out(rec), rays(n*n,Ray{}), list(show) {
        set<int> all;
        for(int p=0;p<n*n;++p){
            int id=centre_out(n,p/n)*n+centre_out(n,p%n);
            if(id<0 || id>=n*n || !all.insert(id).second)
                throw logic_error("initial ordering");
            cells[k][p]=id;
            // Each ray includes its queen, continues through any other
            // queens, and stops only at the edge.
            for(int dr=-1;dr<=1;++dr) for(int dc=-1;dc<=1;++dc) if(dr || dc){
                for(int r=p/n,c=p%n;r>=0 && c>=0 && r<n && c<n;r+=dr,c+=dc){
                    int q=r*n+c;
                    rays[p][q/64] |= uint64_t(1)<<(q%64);
                }
            }
        }
        traverse(k,maximum-2,Ray{},n*n);
        if(out.level[0].empty() || out.attacking[0]==int(out.level[0].size()))
            throw logic_error("no independent placement reaches proposed value");
    }

    // Score again, cell by cell. Each pair sharing a line causes a queen's
    // own square to be covered at least twice.
    void emit(int computed) {
        bool attacked=false;
        int score=0;
        Placement P;
        for(int i=0;i<k;++i) {
            int x=draft[i]/n-(n-1)/2, y=draft[i]%n-(n-1)/2;
            out.radius=max({out.radius,abs(x),abs(y)});
            P.emplace_back(x,y);
        }
        sort(P.begin(),P.end());
        if(adjacent_find(P.begin(),P.end())!=P.end()) throw logic_error("repeated cell");
        for(int p=0;p<n*n;++p) {
            int num=0;
            bool occupied=false;
            for(int i=0;i<k;++i){
                int q=draft[i], dr=abs(p/n-q/n),dc=abs(p%n-q%n);
                if(!dr || !dc || dr==dc) ++num;
                if(p==q) occupied=true;
            }
            if(num) ++score;
            if(occupied && num>=2) attacked=true;
        }
        int gap=maximum-score;
        if(score!=computed || gap<0 || gap>2) throw logic_error("score or prediction");
        if(!out.level[gap].insert(P).second) throw logic_error("duplicate placement");
        out.attacking[gap]+=attacked;
        if(list) {
            cout<<k<<' '<<n<<' '<<gap<<' '<<attacked;
            for(auto [x,y]:P) cout<<' '<<x<<','<<y;
            cout<<'\n';
        }
    }

    // A successful set must contain a square with r*g >= need. Pick the
    // earliest such member in the fixed order. Only earlier members meeting
    // the same threshold are forbidden in its child. Keep earlier low gains.
    void traverse(int r,int need,const Ray& covered,int count){
        ++out.nodes;
        if(count<r) return;
        int *ids=cells[r], *g=gain[r], high=-1;
        for(int i=0;i<count;++i){
            const auto &ray=rays[ids[i]];
            int a=0;
            for(int b=0;b<nw;++b) a+=__builtin_popcountll(ray[b] & ~covered[b]);
            g[i]=a;
            high=max(high,a);
        }
        if(r*high<need) return;
        for(int i=0;i<count;++i){
            if(r*g[i]<need) continue;
            draft[k-r]=ids[i];
            if(r==1) {
                emit(maximum-2-need+g[i]);
            } else {
                int m=0;
                for(int j=0;j<count;++j) {
                    if(j<=i && r*g[j]>=need) continue;
                    // If both i and j appear, each of the other r-2 squares
                    // contributes at most the largest gain in this parent.
                    if((r-2)*high+g[i]+g[j]<need) continue;
                    cells[r-1][m++]=ids[j];
                }
                if(m<r-1) continue;
                Ray next;
                const auto &ray=rays[ids[i]];
                for(int b=0;b<nw;++b) next[b]=covered[b]|ray[b];
                traverse(r-1,need-g[i],next,m);
            }
        }
    }
};

int main(int argc,char** argv){
    bool list=argc==2 && string(argv[1])=="--sets";
    if(argc>1 && !list) return 2;
    if(!list)
        cout<<"k,n,maximum,count0,count1,count2,attacks0,attacks1,attacks2,"
              "same0,same1,same2,common,radius,calls\n";
    for(int k:{5,6}) {
        int begin=k==5 ? 9 : 13;
        array<Record,50> data;
        for(int n=begin;n<=49;++n) Audit(k,n,data[n],list);
        if(list) continue;
        // Intersect all optimal families from n to 49. The last two boards
        // seed the separate proof for larger n.
        array<Family,50> common;
        common[49]=data[49].level[0];
        for(int n=48;n>=begin;--n){
            auto &a=data[n].level[0], &b=common[n+1];
            set_intersection(a.begin(),a.end(),b.begin(),b.end(),
                             inserter(common[n],common[n].end()));
        }
        for(int n=begin;n<=49;++n){
            auto &s=data[n];
            cout<<k<<','<<n<<','<<predicted(k,n);
            for(auto &f:s.level) cout<<','<<f.size();
            for(auto a:s.attacking) cout<<','<<a;
            for(int j=0;j<=2;++j){
                cout<<',';
                if(n<=47) cout<<(s.level[j]==data[n+2].level[j]);
            }
            cout<<','<<common[n].size()<<','<<s.radius<<','<<s.nodes<<endl;
        }
    }
}
