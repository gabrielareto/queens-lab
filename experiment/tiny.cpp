// Casos extraídos de la lectura ciega. Columnas y filas desde 0.
#define main embedded_test_main
#include "centro.cpp"
#undef main
#include <cassert>
#include <map>
#ifdef NDEBUG
#error Se requieren las aserciones
#endif
using Tables=map<pair<B,B>,I>;
static Tables decode(Solve& s,const vector<Solve::Word>& v){
    Tables table;
    for(auto w:v)assert(table.emplace(make_pair(s.markof(w),s.dataof(w)),s.value(w)).second);
    return table;
}
static void init(Solve& s){
    s.memo.resize(1u<<(2*s.n-2)); s.hist.resize(1u<<s.n); s.present.resize(1u<<s.n);
}
static I lookup(const Tables& t,B m,B c){
    auto it=t.find({m,c});return it==t.end()?0:it->second;
}
int main(){
    opt=Options{};
    for(B row:{2u,1u}){
        Solve s(3,0,{0,row,1}); init(s);
        auto p=decode(s,s.sweep(true,true)),q=decode(s,s.sweep(true));
        assert(lookup(p,0,1)==1&&lookup(p,1,1)==1);
        if(row==2)assert(!q.count({0,3}));
        else assert(lookup(q,0,1)==2);
    }
    cout<<"n=3 cancelación y multiplicidad OK"<<endl;
    Solve one(3,0,{0,2,0}); init(one);
    auto empty=one.sweep(true,true);
    auto orig=decode(one,one.sweep(true));
    Solve::Directory e(one,empty);
    vector<Solve::Word> extra;
    one.gather_group<true>(empty,e,2,9,2,2,2,0,extra);
    assert(one.rightcost[0][4]*2==3353706422LL);
    assert(one.col[7]-one.col[2]+one.D+one.G[1]==2486387550LL);
    assert(!orig.count({9,2})&&lookup(decode(one,extra),9,2)==1);
    cout<<"n=3 sólo centro, destino 9 sin las guardas 1, con guardas 0 OK"<<endl;
    Solve s(5,0,{0,1,2,0,1}); init(s);
    auto h=decode(s,s.sweep(false)),b=decode(s,s.sweep(true));
    auto pred=s.sweep(true,true);
    Solve::Directory index(s,pred);
    vector<Solve::Word> out;
    s.gather_group<true>(pred,index,2,1,0,2,3,0,out);
    auto raw=decode(s,out);
    assert(lookup(h,1,1)==1&&lookup(b,1,3)==0&&lookup(raw,1,3)==1&&(1&3));
    cout<<"n=5 M=1 C=1 D=3 producto con filtro 0, sin filtro 1, columnas compartidas OK"<<endl;
    Solve sym(3,0,{1,2,1});sym.run();
    assert(sym.shared&&sym.ans[2]==0);
    Solve asym(3,0,{1,0,0});asym.run();
    assert(!asym.shared&&asym.ans[1]==1);
    cout<<"n=3 simetría y asimetría OK"<<endl;
}
