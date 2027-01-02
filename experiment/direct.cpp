// Independent all-degree bitboard search, ordinary board with transparent holes.
// The first nonempty row, not necessarily row 0, determines the reflection weight.
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
using Mask = std::uint32_t;
using Count = std::uint64_t;
struct Board {
    int n;
    Mask row[13]{};
    Count q[14]{1};
    void visit(int p,Mask cols,Mask l,Mask r,int k,Count weight){
        for(;p<n;++p,l<<=1,r>>=1){
            Mask x=row[p]&~(cols|l|r);
            q[k+1]+=weight*__builtin_popcount(x);
            if(p+1==n)break;
            while(x){
                Mask m=x&-x;
                x^=m;
                visit(p+1,cols|m,(l|m)<<1,(r|m)>>1,k+1,weight);
            }
        }
    }
    void count(bool useReflection){
        for(int p=0;p<n;++p)for(int c=0;c<n;++c)
            if(((row[p]>>c)^(row[p]>>(n-1-c)))&1)useReflection=false;
        for(int p=0;p<n;++p)for(int c=0;c<n;++c){
            Mask m=1u<<c;
            if(!(row[p]&m)||(useReflection && 2*c>=n))continue;
            Count w=useReflection && 2*c!=n-1 ? 2:1;
            q[1]+=w;
            visit(p+1,m,m<<1,m>>1,1,w);
        }
    }
};
int main(int argc,char** argv){
    bool reflect=true;
    if(argc>1 && std::string(argv[argc-1])=="--plain"){--argc;reflect=false;}
    if(argc<2||argc>3)return 2;
    Board b{};
    b.n=std::atoi(argv[1]);
    if(b.n<1||b.n>13)return 2;
    std::ifstream in;
    if(argc==3)in.open(argv[2]);
    for(int p=0;p<b.n;++p){
        std::string s(b.n,'.');
        if(argc==3 && (!(in>>s)||int(s.size())!=b.n||s.find_first_not_of(".#")!=std::string::npos))return 2;
        for(int c=0;c<b.n;++c)if(s[c]=='.')b.row[p]|=1u<<c;
    }
    b.count(reflect);
    std::cout<<b.n<<" 0";
    for(int i=0;i<=b.n;++i)std::cout<<" "<<b.q[i];
    std::cout<<"\n";
}
