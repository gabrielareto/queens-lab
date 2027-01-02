// No se usa moves_from, admissible, need, swapmark ni inverse para formar el oráculo.
#include <cassert>
#include <map>
#include <random>
#include <set>
#include <cstdint>
#include <tuple>
#include <vector>
static void observe(std::vector<__int128_t>&,const uint64_t*,size_t,const uint64_t*,size_t,int64_t);
// En esta traducción, observar las entradas reales de cross al invocarlo desde odd.
// La declaración (const...) y la llamada de fast (a.data()...) quedan intactas.
#define cross(F,...) hook_##F,__VA_ARGS__)
#define hook_const cross(const
#define hook_a cross(a
#define hook_top [this](auto... args){auto want=ans;observe(want,args...);this->cross(args...);assert(ans==want);}(top
#define main embedded_main
#include "centro.cpp"
#undef main
#undef hook_top
#undef hook_a
#undef hook_const
#undef cross
#ifdef NDEBUG
#error Se requieren las aserciones
#endif

using Word=uint64_t;
using Group=map<B,I>;
using Table=map<B,Group>;
static mt19937 gen(393578);
static I arc_moves=0,move_queries=0,layer_keys=0,layer_pairs=0;
static I arcs=0,queries=0,boards=0,runs=0,shared_runs=0,swept=0,groups_seen=0,
    top_seen=0,low_seen=0,wide_extra=0,last_extra=0,last_negative=0,cancelled=0,hits=0;
static const Table *expected_top,*expected_bottom;
static int side;
static set<B> seen;
static B bit_at(int j){return B(1)<<j;}
static B full(int n){return bit_at(n)-1;}

// Lectura directa de los campos, sin las funciones de desempaquetado del programa.
static B mark(Word w){return B(w>>(24+side));}
static B columns(Word w){return B(w>>24)&full(side);}
static I coeff(Word w){return I(w&full(24))-(I(1)<<23);}
static void observe(vector<Z>& want,const Word *x,size_t a,const Word *y,size_t b,I s){
    assert(a&&b);
    B m=mark(*x);
    assert(seen.insert(m).second);
    assert(s==(__builtin_parity(m)?-1:1));
    auto check=[&](const Word *w,size_t n,const Table& t){
        Group got;
        for(size_t j=0;j<n;++j){
            assert(mark(w[j])==m);
            assert(got.emplace(columns(w[j]),coeff(w[j])).second);
        }
        assert(t.at(m)==got);
    };
    check(x,a,*expected_top);check(y,b,*expected_bottom);
    // Incremento por grado de esta única máscara antes de ver la siguiente.
    for(size_t i=0;i<a;i++)for(size_t j=0;j<b;j++){
        B u=columns(x[i]),v=columns(y[j]);
        if(!(u&v))want[__builtin_popcount(u|v)]+=Z(s)*coeff(x[i])*coeff(y[j]);
    }
    groups_seen++;top_seen+=I(a);low_seen+=I(b);
}

// Paso físico hacia arriba. Cada bit representa una diagonal que llega a la fila
// central. Se siguen las líneas individualmente hasta la fila que está encima.
// En el destino se codifica su intersección con el corte visto desde arriba.
template<class Emit> static void forward(int n,B prev,B row,Emit emit){
    for(int q=-1;q<n;q++){
        if(q>=0&&!(row&bit_at(q)))continue;
        int s=1;bool ok=true;B dest=0;
        auto arrival=[&](int c,int dc){
            if(c==q){s=-s;return;}
            if(c+dc<0||c+dc>=n){ok=false;return;}
            dest|=bit_at(dc==1?n-1+c:c-1);
        };
        for(int i=0;i<n-1;i++){
            if(prev&bit_at(i))arrival(i+1,1);
            if(prev&bit_at(i+n-1))arrival(i,-1);
        }
        if(!ok)continue;
        if(q<0){emit(dest,0,s);continue;}
        for(int open=0;open<4;open++){
            B m=dest;
            if(open&1){if(q==n-1)continue;m|=bit_at(n-1+q);}
            if(open&2){if(!q)continue;m|=bit_at(q-1);}
            emit(m,bit_at(q),s);
        }
    }
}

using Edge=tuple<B,B,int>;
static void inverse_test(int n){
    Solve s(n,0,vector<B>(n));
    B last=full(2*n-2);
    auto incoming=[&](B row,B m,vector<Edge>& got){
        got.clear();
        s.inverse(row,m>>(n-1),(m&full(n-1))*2,[&](B p,B x,I sign){
            assert(p<=last&&(!(x&(x-1)))&&(x&row)==x);
            assert(sign==1||sign==-1);
            got.emplace_back(p,x,sign);
        });
        sort(got.begin(),got.end());
        for(size_t i=1;i<got.size();i++)
            assert(get<0>(got[i-1])!=get<0>(got[i])||get<1>(got[i-1])!=get<1>(got[i]));
        queries++;arcs+=I(got.size());
    };
    vector<Edge> got,want;
    auto outgoing=[&](B row,B before){
        want.clear();got.clear();
        forward(n,before,row,[&](B d,B x,int){want.emplace_back(d,x,0);});
        s.moves(row,(before&full(n-1))*2,before>>(n-1),[&](B x,B l,B r){
            assert(!(l&1u)&&l<=full(n)&&r<=full(n-1));
            got.emplace_back(r|(l/2<<(n-1)),x,0);
        });
        sort(want.begin(),want.end());sort(got.begin(),got.end());
        assert(got==want);
        move_queries++;arc_moves+=I(got.size());
    };
    if(n<=9){
        // Todas las máscaras origen y destino, incluidas las inalcanzables.
        vector<vector<Edge>> pred(last+1);
        for(B p=0;p<=last;p++)
            forward(n,p,full(n),[&](B m,B x,int sign){pred.at(m).emplace_back(p,x,sign);});
        vector<B> rows;
        if(n<=7){for(B row=0;row<=full(n);row++)rows.push_back(row);}
        else{
            rows={0,full(n),0x155,0xaa};
            for(int i=0;i<n;i++)rows.push_back(bit_at(i));
        }
        for(B m=0;m<=last;m++){
            sort(pred[m].begin(),pred[m].end());
            for(B row:rows){
                want.clear();
                for(auto e:pred[m])if((get<1>(e)&row)==get<1>(e))want.push_back(e);
                incoming(row,m,got);assert(want==got);outgoing(row,m);
            }
        }
    }else{
        // En lados grandes comprobar los dos sentidos por muestreo independiente.
        for(int j=0;j<2048;j++){
            B row=j%2?gen()&full(n):full(n),m=gen()&last,p=gen()&last;
            outgoing(row,p);incoming(row,m,got);
            for(auto [before,x,sign]:got){
                int count=0;
                forward(n,before,row,[&](B d,B z,int t){count+=(d==m&&z==x&&sign==t);});
                assert(count==1);
            }
            forward(n,p,row,[&](B d,B x,int t){
                incoming(row,d,got);
                assert(binary_search(got.begin(),got.end(),Edge(p,x,t)));
            });
        }
    }
}

// Asignar directamente un turno y una columna libre a cada llegada.
static bool match(int n,int depth,B free_cols,B used_times,B arrivals){
    if(!arrivals)return true;
    int i=31-__builtin_clz(arrivals);
    for(int d=0;d<n-depth&&d+i<n;d++){
        if((free_cols&bit_at(d+i))&&!(used_times&bit_at(d))&&
            match(n,depth,free_cols-bit_at(d+i),used_times|bit_at(d),arrivals-bit_at(i)))
            return true;
    }
    return false;
}
struct Oracle{
    int n,a;
    vector<B> board;
    I D=0,H=0,w[28]{},h[14]{},g[14]{},e[14]{};
    explicit Oracle(vector<B> b):n(int(b.size())),a(n/2),board(move(b)){
        auto square=[](I t){return t*t;};
        auto positive=[](I t){return t>0?t:0;};
        I z=square(1155*n)+square(1614*n);
        for(int i=1;i<2*n;i++){
            I u=20460*n-20000*i;
            D+=2*positive(z-square(u));
            w[i]=positive(square(positive(u))-z);
        }
        for(int c=0;c<n;c++){
            H+=h[c]=2*positive(square(10000*(2*c+1-n))-square(1155*n));
            g[c]=2*positive(square(positive(10460*n-10000*(2*c+1)))-square(1614*n));
            e[c]=z-square(460*n)+I(460*n)*20000*(2*c+1);
        }
    }
    bool guard(int p,int height,B cols,B m)const{
        B left=0,right=0,free_right=0;
        for(int i=1;i<n;i++){
            if(m&bit_at(i-1))left|=bit_at(i);
            if(m&bit_at(n-1+n-1-i))right|=bit_at(i);
        }
        I t=0;
        for(int i=0;i<n;i++){
            if(cols&bit_at(i))t+=h[i];
            else free_right|=bit_at(n-1-i);
        }
        if(!match(n,p,full(n)^cols,0,left)||!match(n,p,free_right,0,right))return false;
        I past=t+D;
        for(int i=0;i<p;i++)past+=g[i];
        for(int i=1;i<n;i++){
            if(left&bit_at(i))past-=w[i];
            if(right&bit_at(i))past-=w[i];
        }
        if(past<0)return false;
        for(int j=0;j<=p;j++){
            I future=H-t+D;
            for(int i=j;i<j+n-p;i++)future+=g[i];
            for(int i=j;i<j+height-p;i++)future+=e[i];
            for(int i=1;i<n;i++){
                if(left&bit_at(i))future-=w[n-i+j];
                if(right&bit_at(i))future-=w[n-i+j];
            }
            if(future<0)return false;
        }
        return true;
    }
    template<class Visit> void placements(int p,bool lower,Visit visit)const{
        // Prueba geométrica por pares de casillas, sin propagación de máscaras.
        int col[14]{};
        auto enumerate=[&](auto&& self,int r,B occ)->void{
            if(r==p){visit(col,occ);return;}
            col[r]=-1;self(self,r+1,occ);
            for(int j=0;j<n;j++){
                if(!(board[lower?n-1-r:r]&bit_at(j))||(occ&bit_at(j)))continue;
                bool ok=true;
                for(int i=0;i<r;i++)if(col[i]>=0&&abs(col[i]-j)==r-i)ok=false;
                if(ok){col[r]=j;self(self,r+1,occ|bit_at(j));}
            }
        };
        enumerate(enumerate,0,0);
    }
    Table direct(int p,int height,bool lower)const{
        Table t;
        placements(p,lower,[&](int *c,B occ){
            B live=0;
            for(int i=0;i<p;i++)if(c[i]>=0){
                int l=c[i]+p-i,r=c[i]-p+i;
                if(l<n)live|=bit_at(l-1);
                if(r>=0)live|=bit_at(n-1+r);
            }
            for(B m=live;;m=(m-1)&live){
                if(guard(p,height,occ,m)){
                    B dest=m;
                    if(lower&&p==height){
                        dest=0;
                        for(int i=0;i<2*n-2;i++)if(m&bit_at(i))
                            dest|=bit_at(i<n-1?i+n-1:i-n+1);
                    }
                    t[dest][occ]++;
                }
                if(!m)break;
            }
        });
        return t;
    }
};

// Comparación del barrido con la ruta de distribución completa a profundidad a.
// Ordenar también por columnas, ya que el orden dentro de cada grupo es libre.
static void compare_layer(Solve& s,bool lower,vector<Word> actual){
    assert(!opt.whole);
    opt.whole=true;
    vector<Word> other=s.sweep(lower,lower);
    opt.whole=false;
    sort(actual.begin(),actual.end());sort(other.begin(),other.end());
    assert(actual==other);
    layer_keys+=I(actual.size());layer_pairs++;
}

static void trial(const vector<B>& board,bool witness=false){
    int n=side=int(board.size()),a=n/2;
    Oracle ref(board);
    Table top=ref.direct(a,a,false),pred=ref.direct(a,a+1,true),checked=ref.direct(a+1,a+1,true);
    bool sym=true;
    for(int i=0;i<a;i++)if(board[i]!=board[n-1-i])sym=false;
    opt=Options{};
    {
        Solve s(n,0,board);
        s.memo.resize(bit_at(2*n-2));s.hist.resize(1u<<n);s.present.resize(1u<<n);
        auto check=[&](const Table& t,bool lower,bool shorten){
            auto words=s.sweep(lower,shorten);
            Table got;B old=0;
            for(Word v:words){
                assert(old<=mark(v));old=mark(v);
                assert(got[mark(v)].emplace(columns(v),coeff(v)).second);
                swept++;
            }
            assert(got==t);
            if(a>=5&&(lower==shorten))compare_layer(s,lower,words);
            if(!shorten)return;
            Solve::Directory dir(s,words);
            assert(dir.g.size()==t.size());
            for(auto& [m,group]:t){
                auto p=dir.find(m);
                assert(p&&p->mark==m&&p->last-p->first==group.size());
                for(size_t k=p->first;k<p->last;k++)assert(mark(words.at(k))==m);
                if(m&&!t.count(m-1))assert(!dir.find(m-1));
                if(m<full(2*n-2)&&!t.count(m+1))assert(!dir.find(m+1));
            }
        };
        check(pred,true,true);check(top,false,false);check(checked,true,false);
    }
    Table raw;
    I readouts=0,rawlast=0,outer=0;
    for(auto& [p,g]:pred){
        outer+=I(g.size());
        for(auto [c,z]:g){
            if(sym&&!ref.guard(a,a,c,p))wide_extra++;
            else if(sym)assert(top.at(p).at(c)==z);
        }
        forward(n,p,board[a],[&](B m,B x,int sign){
            if(!top.count(m))return;
            readouts+=I(g.size());
            for(auto [c,z]:g)if(!(c&x)){
                raw[m][c|x]+=sign*z;rawlast++;
            }
        });
    }
    if(witness){
        // Sin filtro de destino puede quedar un término negativo. Los tres
        // únicos predecesores admisibles dan +1,-1,-1. El cuarto falla (S).
        assert(pred.at(5124).at(401)==1&&pred.at(5156).at(401)==1&&pred.at(21508).at(401)==1);
        assert(!ref.guard(4,5,401,21540));
        assert(top.at(2090).size()==1&&top.at(2090).at(83)==1);
        assert(raw.at(2090).at(465)==-1&&(83&465)==81&&!checked.count(2090));
    }
    I compatible_pairs=0;
    vector<Z> q(n+1),direct_q(n+1);
    for(auto& [m,g]:raw){
        for(auto j=g.begin();j!=g.end();){
            if(!j->second){cancelled++;j=g.erase(j);}
            else ++j;
        }
        for(auto [c,v]:g){
            if(v<0)last_negative++;
            if(!checked.count(m)||!checked.at(m).count(c)){
                last_extra++;
                for(auto [x,w]:top.at(m)){(void)w;assert(c&x);}
            }else assert(checked.at(m).at(c)==v);
        }
    }
    for(auto& [m,g]:checked)if(top.count(m)){
        for(auto [c,v]:g){
            assert(raw.at(m).at(c)==v);
            for(auto [x,w]:top.at(m))if(!(c&x)){
                q[__builtin_popcount(c|x)]+=Z(v)*w*(__builtin_parity(m)?-1:1);
                compatible_pairs++;
            }
        }
    }
    ref.placements(n,false,[&](int*,B occ){direct_q[__builtin_popcount(occ)]++;});
    assert(q==direct_q);
    for(bool filter:{false,true})for(bool reflect:{true,false}){
        if(!sym&&!reflect)continue;
        opt=Options{};opt.checklast=filter;opt.reflect=reflect;
        expected_top=&top;expected_bottom=filter?&checked:&raw;
        seen.clear();
        Solve s(n,0,board);s.run();
        assert(s.shared==(sym&&reflect));
        for(auto block:s.blocks)assert(!block);
        for(auto in_use:s.present)assert(!in_use);
        assert(s.outer==outer&&s.readouts==readouts&&s.rawlast==rawlast);
        assert(s.hits==compatible_pairs&&s.ans==direct_q);
        I nonzero=0,maxbatch=0;
        for(auto& [m,g]:*expected_bottom)if(!g.empty()&&top.count(m)){
            assert(seen.count(m));nonzero+=I(g.size());maxbatch=max(maxbatch,I(g.size()));
        }
        assert(s.nonzero==nonzero&&s.maxbatch==maxbatch&&s.groups==I(seen.size()));
        runs++;shared_runs+=s.shared;hits+=s.hits;
    }
    boards++;
}
int main(){
    for(int n=1;n<=13;n+=2)inverse_test(n);
    cout<<"inverse queries "<<queries<<" arcs "<<arcs<<" moves queries "<<move_queries
        <<" arcs "<<arc_moves<<endl;
    for(int n:{1,3}){
        for(B b=0;b<=full(n*n);b++){
            vector<B> bd(n);
            for(int i=0;i<n;i++)bd[i]=(b>>(i*n))&full(n);
            trial(bd);
        }
    }
    for(int n:{5,7,9,11,13}){
        int a=n/2;
        for(int j=0;j<20;j++){
            vector<B> bd(n);
            for(B& x:bd){
                if(n<=7)x=gen()&full(n);
                else{x=bit_at(gen()%n);if(n<=9||j%4==0)x|=bit_at(gen()%n);}
            }
            if(!(j&1))for(int r=0;r<a;r++)bd[n-1-r]=bd[r];
            if(j%5==1)bd[a]=0;
            if(j%5==2)bd[a]=bit_at(0)|bit_at(n-1);
            if(j%5==3)bd[a]=full(n);
            trial(bd);
        }
        if(n<=9){
            vector<B> bd(n,full(n));trial(bd);
            bd[a]=0;trial(bd);
            bd[a]=bit_at(0)|bit_at(n-1);bd[0]^=1;trial(bd);
        }
        if(n==9){
            vector<B> special;
            for(int c:{0,6,4,1,6,7,4,0,8})special.push_back(bit_at(c));
            trial(special,true);
        }
        cout<<"through n="<<n<<" boards "<<boards<<" swept "<<swept
            <<" wide-extra "<<wide_extra<<" last-extra "<<last_extra<<" negative "<<last_negative<<endl;
    }
    assert(wide_extra&&last_extra&&last_negative&&cancelled);
    // Prefijos más densos: ambos lados completos para 11, cuatro opciones
    // por fila para 13. No se computa el total Q en estos dos casos.
    opt=Options{};
    for(int n:{11,13}){
        vector<B> b(n,full(n));
        if(n==13)for(int i=0;i<n;i++){
            b[i]=0;for(int u:{0,2,7,8})b[i]|=bit_at((3*i+u)%n);
        }
        Solve s(n,0,b);
        s.memo.resize(bit_at(2*n-2));s.hist.resize(1u<<n);s.present.resize(1u<<n);
        for(bool lower:{false,true})compare_layer(s,lower,s.sweep(lower,lower));
    }
    cout<<"prefix pairs "<<layer_pairs<<" keys "<<layer_keys<<endl;
    cout<<"runs "<<runs<<" shared "<<shared_runs<<" groups "<<groups_seen
        <<" observed top "<<top_seen<<" bottom "<<low_seen<<" disjoint pairs "<<hits
        <<" cancelled lower keys "<<cancelled<<endl;
}
