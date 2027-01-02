// GNU C++17. Two sweeps of the signed DP, meeting at the fixed middle cut.
// Example: ./centro 9 0 [board.txt]    or ./centro --batch < tests.txt
// In compact odd mode, --full-layer keeps the old two complete layers.
// --check-last reinstates destination guards before pairing each group.
// Modes 0 explicit, 1 projected, 2 explicit forcing zeta, 3 unpruned explicit,
// 4 explicit without the optional column injection test. Sides 1..12 or 13 (compact 0).
// All costs are multiplied by (20000*n)^2/alpha. Integer arithmetic throughout.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <deque>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using B=uint32_t;
using I=int64_t;
using Z=__int128_t;
static I sq(I x){return x*x;}
static I pos(I x){return max(I(0),x);}
static int pc(B x){return __builtin_popcount(x);}
static int bit(B x){return __builtin_ctz(x);}
static string decimal(Z z){
    if(z<0)return "-"+decimal(-z);
    if(z<10)return string(1,char('0'+z));
    return decimal(z/10)+decimal(z%10);
}
static bool fit(B v,B cols,int rows){
    while(v){
        B first=v&-v;
        cols&=-first;
        if(!cols || (cols&-cols)>=(first<<rows))return false;
        v&=v-1;cols&=cols-1;
    }
    return true;
}
struct Record{
    B marks,data; // L + (R << n), then explicit column mask or projected degree
    I t,z; // column cost (projected only) and signed coefficient
    bool operator<(const Record& y)const{
        if(marks!=y.marks)return marks<y.marks;
        if(data!=y.data)return data<y.data;
        return t<y.t;
    }
};
using Timer=chrono::steady_clock;
// Mode 0 selects the compact implementation. --legacy restores the v2 path.
// --two disables reflection. --intervals uses v2's column filter.
// In projected mode 1 only, --quota uses cost windows and a joint guard.
// --old-join evaluates the old direct/zeta rule on compact groups.
struct Options{bool exact=true,reflect=true,legacy=false,oldjoin=false,quota=false,whole=false,checklast=false;};
static Options opt;
struct Solve{
    double meet_s=0, sort_s=0;
    int n,mode;
    bool projected;
    B all;
    vector<B> board,rev;
    vector<I> col,leftcost;
    vector<vector<I>> rightcost;
    I D=0,G[14]{},E[14]{};
    I choose[14][14]{};
    vector<Z> ans;
    I expanded=0,sent=0,badPast=0,badFuture=0,badFit=0,peak=0,zetas=0,pairs=0;
    Solve(int n_,int md,vector<B> rows): n(n_),mode(md),projected(md==1),
        all((1u<<n)-1),board(move(rows)),rev(all+1),col(all+1),leftcost(all+1),
        rightcost((n+1)/2+1,vector<I>(all+1)),ans(n+1){
        constexpr I T=20000;
        const I b=projected?20500:20460, u=projected?1140:1155, v=projected?1400:1614;
        const I z=sq(u)+sq(v), zn=z*n*n;
        auto w=[&](I i){return pos(sq(pos(b*n-T*i))-zn);};
        for(int i=1;i<2*n;i++)D+=2*pos(zn-sq(T*i-b*n));
        for(int i=1;i<=n;i++){
            G[i]=G[i-1]+2*pos(sq(pos((b-T/2)*n-T*i+T/2))-sq(v*n));
            E[i]=projected?zn*i:(z-sq(b-T))*n*n*i+(b-T)*T*n*sq(i);
        }
        // A table on single masks costs O*(2^n), also within the projected bound.
        for(B x=1;x<=all;x++){
            B prev=x&(x-1);int c=bit(x);
            rev[x]=(rev[x>>1]>>1)|((x&1)<<(n-1));
            col[x]=col[prev]+2*pos(sq(T*c+T/2-T*n/2)-sq(u*n));
            leftcost[x]=leftcost[prev]+w(c);
            for(size_t j=0;j<rightcost.size();j++)
                rightcost[j][x]=rightcost[j][prev]+w(n-c+I(j));
        }
        for(int i=0;i<=n;i++){
            choose[i][0]=1;
            for(int j=1;j<=i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
        }
    }
    // The projected cost t includes repeated columns. Individual evaluations
    // use S, whereas the guard on the sum of both t's is independent of S.
    I fee[2][14]{},low[14]{},high[14]{},rejected_quota=0;
    void quota_init(){
        vector<I> fees;
        for(int i=0;i<n;++i)fees.push_back(col[1u<<i]);
        sort(fees.begin(),fees.end());
        for(int i=0;i<n;++i){
            low[i+1]=low[i]+fees[i];
            high[i+1]=high[i]+fees[n-1-i];
        }
    }
    void quota_prepare(bool lower,int p,B S){
        for(int s=0;s<2;s++)for(int j=0;j<n;++j){
            I best=col[all]+1;
            for(int d=0;d<n-p;++d){
                int c=s?j-d:j+d;
                if(c>=n||c<0)break;
                if((board[lower?n-1-p-d:p+d]&S)&(1u<<c))
                    best=min(best,col[1u<<c]);
            }
            fee[s][j]=best;
        }
    }
    bool quota_pass(B x,int s,I t)const{
        for(;x;x&=x-1)t+=fee[s][bit(x)];
        return t<=col[all];
    }
    // Within each degree the two groups are already sorted by cost. Both
    // ends of the permitted window are monotone as the first cost decreases.
    void quota_cross(const Record *x,size_t a,const Record *y,size_t b,int s,I sign){
        for(size_t i=0,u;i<a;i=u){
            u=i+1;while(u<a&&x[u].data==x[i].data)++u;
            for(size_t j=0,v;j<b;j=v){
                v=j+1;while(v<b&&y[v].data==y[j].data)++v;
                int k=int(x[i].data+y[j].data);
                if(k<s)continue;
                I z=0;Z sum=0;
                size_t l=j,h=j;
                for(size_t r=u;r>i;){
                    --r;
                    while(h<v&&y[h].t+x[r].t<=high[k])z+=y[h++].z;
                    while(l<h&&y[l].t+x[r].t<low[k])z-=y[l++].z;
                    sum+=Z(z)*x[r].z;
                    ++pairs;
                }
                ans[k]+=sum*sign*choose[n-s][k-s]*((k-s)%2?-1:1);
            }
        }
    }

    // p rows processed in this sweep, A is its final height, d=A-p.
    // Lag j=p-a in the proof. Only the current half is assumed legal.
    bool admissible(int p,int d,B c,B l,B r,I t){
        if(mode==3)return true;
        B y=rev[r];
        if(leftcost[l]+leftcost[y]>t+G[p]+D){++badPast;return false;}
        I budget=col[all]-t+D;
        for(int j=0;j<=p;j++){
            if(rightcost[j][l]+rightcost[j][y]>
                 budget+G[n-p+j]-G[j]+E[d+j]-E[j]){
                ++badFuture;return false;
            }
        }
        if(projected && opt.quota && (!quota_pass(l,0,t)||!quota_pass(r,1,t))){
            ++rejected_quota;return false;
        }
        if(mode==0 && opt.exact && !opt.legacy){
            if(need(l,all^c)>n-p||need(y,all^rev[c])>n-p){++badFit;return false;}
        }else if((mode==0||mode==2)&&(!fit(l,all^c,n-p)||!fit(y,all^rev[c],n-p))){
            ++badFit;return false;
        }
        return true;
    }
    // Geometry common to a full transition and to mask discovery. The caller
    // supplies the permitted pieces, with or without the occupied-column test.
    template<class Visit>
    void moves(B row,B l,B r,Visit visit)const{
        B choices=row|(1u<<n);
        B must=(l&(1u<<(n-1)))|(r&1);
        if(must&(must-1))return;
        if(must)choices&=must;
        while(choices){
            B x=choices&-choices;choices^=x;x&=all;
            B L=(l&~x)<<1, R=(r&~x)>>1;
            B dl=(x<<1)&all, dr=x>>1;
            visit(x,L,R);
            if(dl)visit(x,L|dl,R);
            if(dr)visit(x,L,R|dr);
            if(dl&&dr)visit(x,L|dl,R|dr);
        }
    }
    template<class Emit>
    void moves_from(int p,int A,B row,B c,B l,B r,B old_data,I old_t,I old_z,Emit emit){
        moves(row&~c,l,r,[&](B x,B a,B b){
            B C=c|x;
            I t=projected?old_t+col[x]:col[C];
            if(!admissible(p,A-p,C,a,b,t))return;
            B data=projected?old_data+bool(x):C;
            I z=((l^r)&x)?-old_z:old_z;
            emit(a,b,data,t,z);
            ++sent;
        });
    }
    vector<Record> half(bool lower,B S){
        int A=lower?n-n/2:n/2;
        vector<Record> layer{{0,0,0,1}},tmp;
        for(int p=1;p<=A;p++){
            B row=board[lower?n-p:p-1]&S;
            if(projected && opt.quota)quota_prepare(lower,p,S);
            expanded+=I(layer.size());tmp.clear();
            for(auto e:layer){
                B c=projected?0:e.data,l=e.marks&all,r=e.marks>>n;
                moves_from(p,A,row,c,l,r,e.data,e.t,e.z,[&](B a,B b,B data,I t,I z){
                    B mark=(lower&&p==A)?(b<<1)|((a>>1)<<n):a|(b<<n);
                    tmp.push_back({mark,data,projected?t:0,z});
                });
            }
            auto st=Timer::now();sort(tmp.begin(),tmp.end());
            layer.clear();
            for(size_t i=0;i<tmp.size();){
                auto e=tmp[i++];
                while(i<tmp.size()&&tmp[i].marks==e.marks&&tmp[i].data==e.data&&tmp[i].t==e.t)
                    e.z+=tmp[i++].z;
                if(e.z)layer.push_back(e);
            }
            sort_s+=chrono::duration<double>(Timer::now()-st).count();peak=max(peak,I(layer.size()));
        }
        return layer;
    }
    void meet(B S){
        vector<Record> a=half(false,S),b=half(true,S);
        auto started=Timer::now();int s=pc(S);
        vector<I> z;
        for(size_t i=0,j=0;i<a.size()&&j<b.size();){
            if(a[i].marks<b[j].marks){++i;continue;}
            if(b[j].marks<a[i].marks){++j;continue;}
            B mark=a[i].marks;
            size_t q=i+1,r=j+1;
            while(q<a.size()&&a[q].marks==mark)++q;
            while(r<b.size()&&b[r].marks==mark)++r;
            I sign=pc(mark)%2?-1:1;
            if(projected && opt.quota){
                quota_cross(a.data()+i,q-i,b.data()+j,r-j,s,sign);
            }else if(projected){
                // t has already been checked. The join uses only marks and degrees.
                array<I,13> top{},bottom{};
                for(size_t x=i;x<q;x++)top[a[x].data]+=a[x].z;
                for(size_t y=j;y<r;y++)bottom[b[y].data]+=b[y].z;
                for(int h=0;h<=n/2;h++)if(top[h])
                    for(int t=max(0,s-h);t<=n-n/2;t++)if(bottom[t]){
                        ++pairs;
                        int k=h+t;
                        ans[k]+=Z(top[h])*bottom[t]*sign*choose[n-s][k-s]*((k-s)%2?-1:1);
                    }
            }else if(mode!=2&&(q-i)*(r-j)<=size_t(n+1)*(n+1)*(all+1)){
                for(size_t x=i;x<q;x++)for(size_t y=j;y<r;y++){
                    ++pairs;
                    if(!(a[x].data&b[y].data))
                        ans[pc(a[x].data|b[y].data)]+=Z(a[x].z)*b[y].z*sign;
                }
            }else{
                ++zetas;
                for(int h=0;h<=n/2;h++){
                    z.assign(all+1,0);
                    for(size_t x=i;x<q;x++)if(pc(a[x].data)==h)z[a[x].data]+=a[x].z;
                    for(B t=1;t<=all;t<<=1)
                        for(B m=0;m<=all;m++)if(m&t)z[m]+=z[m^t];
                    for(size_t y=j;y<r;y++)
                        ans[h+pc(b[y].data)]+=Z(z[all^b[y].data])*b[y].z*sign;
                }
            }
            i=q;j=r;
        }
        meet_s+=chrono::duration<double>(Timer::now()-started).count();
    }
    // Occupied columns and arrivals are expressed in the same orientation.
    // The test relaxes holes and interference from the other orientation.
    // need = minimum number of rows for distinct closures (n+1 if impossible).
    // Arrival v is even at every call. Column zero can never be used.
    vector<unsigned char> memo;
    int need(B v,B free){
        if(!v)return 0;
        auto& m=memo[(size_t(free>>1)<<(n-1))|(v>>1)];
        if(m)return m;
        B last=1u<<(n-1);
        if(v&last){
            int d=(free&last)?need((v^last)<<1,free^last):n;
            return m=(unsigned char)min(n+1,d+1);
        }
        int lo=pc(v),best=n;
        if(lo>pc(free))return m=n+1;
        B options=v&free;
        while(options){
            B x=options&-options;options-=x;
            best=min(best,need((v^x)<<1,free^x));
            if(best+1==lo)return m=lo;
        }
        return m=1+min(best,need(v<<1,free));
    }

    using Word=uint64_t;
    // Mark index: two (n-1)-bit blocks. Data: n column bits. With the
    // column set fixed, a guarded coefficient is at most 7! for n <= 13.
    // Before testing the destination, the absolute sum is at most 4 * 7!.
    static constexpr int shift=24;
    static constexpr I bias=I(1)<<(shift-1);
    static I value(Word w){return I(w&((Word(1)<<shift)-1))-bias;}
    B dataof(Word w)const{return B(w>>shift)&all;}
    B markof(Word w)const{return B(w>>(shift+n));}
    B swapmark(B m)const{return (m>>(n-1))|((m&((1u<<(n-1))-1))<<(n-1));}
    Word pack(B mark,B data,I z)const{
        if(z < -bias || z>=bias)throw overflow_error("coefficient");
        return (((Word(mark)<<n)|data)<<shift)|Word(z+bias);
    }
    // Linear distribution by the two oriented masks. The final column
    // histogram is sparse: only visit and clear columns that were touched.
    vector<Word> aux;
    vector<I> hist;
    vector<B> touched;
    vector<unsigned char> present;
    void reduce(vector<Word>& tmp,vector<Word>& layer){
        const unsigned H=1u<<(n-1);
        vector<size_t> count(H),upper(H);
        for(Word v:tmp){
            B x=markof(v);++count[x&(H-1)];++upper[x>>(n-1)];
        }
        auto offsets=[](vector<size_t>& f){size_t s=0;for(auto& x:f){auto t=x;x=s;s+=t;}};
        offsets(count);offsets(upper);
        aux.resize(tmp.size());
        for(Word v:tmp)aux[count[markof(v)&(H-1)]++]=v;
        for(Word v:aux)tmp[upper[markof(v)>>(n-1)]++]=v;
        for(size_t i=0;i<tmp.size();){
            B m=markof(tmp[i]);touched.clear();
            do{
                Word v=tmp[i++]; B c=dataof(v);
                if(!present[c]){present[c]=1;touched.push_back(c);}
                hist[c]+=value(v);
            }while(i<tmp.size()&&markof(tmp[i])==m);
            for(B c:touched){
                if(hist[c])layer.push_back(pack(m,c,hist[c]));
                present[c]=0;hist[c]=0;
            }
        }
    }
    vector<Word> sweep(bool lower,bool shortByOne=false){
        vector<Word> layer{pack(0,0,1)},tmp;
        int A=lower?n-n/2:n/2;
        for(int p=1;p<=A-int(shortByOne);p++){
            B row=board[lower?n-p:p-1];
            expanded+=I(layer.size());tmp.clear();
            if((n&1) && p==n/2 && p>=5 && opt.exact && !opt.whole){
                vector<Word>().swap(tmp);
                vector<Word>().swap(aux);
                layer=gather_layer(layer,row,p,A-p);
                peak=max(peak,I(layer.size()));
                continue;
            }
            // For a seven-row half the last layer is too big to distribute
            // twice at once. Bucket by the entire high mask before reducing.
            const bool split=p==7;
            vector<deque<Word>> parts(split?1u<<(n-1):0u);
            for(auto e:layer){
                B c=dataof(e),m=markof(e),l=(m<<1)&all,r=m>>(n-1);
                moves_from(p,A,row,c,l,r,c,0,value(e),[&](B a,B b,B C,I,I z){
                    B mark=(lower&&p==A)?(b|((a>>1)<<(n-1))):((a>>1)|(b<<(n-1)));
                    if(split)parts[mark>>(n-1)].push_back(pack(mark,C,z));
                    else tmp.push_back(pack(mark,C,z));
                });
            }
            auto st=Timer::now();
            layer.clear();
            if(split){
                for(auto& part:parts)if(!part.empty()){
                    tmp.assign(part.begin(),part.end());
                    deque<Word>().swap(part);
                    reduce(tmp,layer);
                }
            }else reduce(tmp,layer);
            sort_s+=chrono::duration<double>(Timer::now()-st).count();
            peak = max(peak,I(layer.size()));
        }
        return layer;
    }
    uint64_t compatible[64]{},blocks[128]{};
    bool reuse=false;
    I hits=0,probes=0,groups=0;
    void cross(const Word *a,size_t na,const Word *b,size_t nb,I sign){
        ++groups;
        // Fallback sums by rank, queried at the complementary mask.
        // On sides <=13 the full submask bound 3^n is below (n+1)^2 2^n.
        size_t cap=size_t(n+1)*(n+1)*(all+1);
        size_t ternary=1;for(int u=0;u<n;u++)ternary*=3;
        if((opt.oldjoin||ternary>cap) && na*nb>cap){
            ++zetas;
            vector<I> z(all+1);
            for(int h=0;h<=n/2;h++){
                fill(z.begin(),z.end(),0);
                for(size_t x=0;x<na;x++)if(pc(dataof(a[x]))==h)z[dataof(a[x])]=value(a[x]);
                for(B t=1;t<=all;t<<=1)
                    for(B m=0;m<=all;m++)if(m&t)z[m]+=z[m^t];
                for(size_t y=0;y<nb;y++)
                    ans[h+pc(dataof(b[y]))]+=Z(z[all^dataof(b[y])])*value(b[y])*sign;
            }
            return;
        }
        if(na>nb){swap(a,b);swap(na,nb);}
        // Few entries: no auxiliary structures.
        if(nb<=24 || opt.oldjoin || ternary>cap){
            pairs+=na*nb;
            for(size_t i=0;i<na;i++){
                B x=dataof(a[i]);I w=sign*value(a[i]);
                for(size_t j=0;j<nb;j++){
                    B y=dataof(b[j]);if(x&y)continue;
                    ans[pc(x|y)]+=Z(w)*value(b[j]);++hits;
                }
            }
            return;
        }
        for(size_t j=0;j<nb;j++){
            B y=dataof(b[j]);
            hist[y]=value(b[j]);blocks[y>>6]|=Word(1)<<(y&63);
        }
        for(size_t i=0;i<na;i++){
            B x=dataof(a[i]),free=(all^x)>>6;
            I w=sign*value(a[i]);
            for(B h=free;;h=(h-1)&free){
                Word mask=compatible[x&63]&blocks[h];
                ++probes;
                while(mask){
                    B y=(h<<6)|__builtin_ctzll(mask);
                    mask&=mask-1;
                    ans[pc(x|y)]+=Z(w)*hist[y];++hits;
                }
                if(!h)break;
            }
        }
        for(size_t j=0;j<nb;j++)blocks[dataof(b[j])>>6]=0;
    }
    // Group directory over a sorted, reduced layer. Empty masks need no entry.
    struct Range{B mark;size_t first,last;};
    struct Directory{
        vector<Range> g;
        vector<size_t> byhigh;
        int digits;
        Directory(const Solve& s,const vector<Word>& layer):byhigh((1u<<(s.n-1))+1),digits(s.n-1){
            for(size_t i=0,j;i<layer.size();i=j){
                B m=s.markof(layer[i]);
                for(j=i+1;j<layer.size()&&s.markof(layer[j])==m;++j){}
                g.push_back({m,i,j});++byhigh[(m>>digits)+1];
            }
            partial_sum(byhigh.begin(),byhigh.end(),byhigh.begin());
        }
        const Range* find(B m)const{
            B h=m>>digits;
            auto stop=g.begin()+byhigh[h+1];
            auto pos=lower_bound(g.begin()+byhigh[h],stop,m,[](const Range& x,B y){return x.mark<y;});
            return pos!=stop && pos->mark==m ? &*pos : nullptr;
        }
    };
    I lookups=0,readouts=0,rawlast=0,nonzero=0,maxbatch=0,outer=0;
    bool shared=false;
    // Invert one physical row. l0 and r0 are the images shifted back
    // one step. At a piece x they determine openings, but not closures.
    template<class Pull> void inverse(B row,B l0,B r0,Pull pull)const{
        B last=1u<<(n-1);
        auto issue=[&](B l,B r,B x,I sign){
            if((l&1u)||(r&last))return;
            pull((l>>1)|(r<<(n-1)),x,sign);
        };
        issue(l0,r0,0,1);
        while(row){
            B x=row&-row;row^=x;
            B l=l0&~x,r=r0&~x;
            issue(l,r,x,1);
            issue(l|x,r,x,-1);
            issue(l,r|x,x,-1);
            issue(l|x,r|x,x,1);
        }
    }
    // Sum all predecessor contributions before testing the destination.
    // The guard is a function of (p,d,columns,marks), constant on this sum.
    template<bool Last>
    void gather_group(const vector<Word>& src,const Directory& index,B row,
                      B m,B l0,B r0,int p,int d,vector<Word>& out){
        touched.clear();
        inverse(row,l0,r0,[&](B prev,B x,I mult){
            if constexpr(Last)++lookups;
            const Range *q=index.find(prev);
            if(!q)return;
            if constexpr(Last)readouts+=I(q->last-q->first);
            for(size_t u=q->first;u<q->last;++u){
                Word w=src[u];B c=dataof(w);
                if(c&x)continue;
                c|=x;
                // cross() also uses hist, so initialise each touched slot.
                if(!present[c]){present[c]=1;touched.push_back(c);hist[c]=0;}
                hist[c]+=mult*value(w);
                if constexpr(Last)++rawlast;
            }
        });
        for(B c:touched){
            I z=hist[c];present[c]=0;hist[c]=0;
            if(z && ((Last && !opt.checklast) || admissible(p,d,c,l0<<1,r0>>1,col[c])))
                out.push_back(pack(m,c,z));
        }
    }
    // A bit per possible destination. Omitting columns and guards here only
    // adds candidates. Scanning the bits gives the directory order directly.
    vector<Word> gather_layer(const vector<Word>& src,B row,int p,int d){
        Directory index(*this,src);
        vector<Word> marks(((1u<<(2*n-2))+63)/64),out;
        for(const Range& q:index.g){
            moves(row,(q.mark<<1)&all,q.mark>>(n-1),[&](B,B a,B b){
                B m=(a>>1)|(b<<(n-1));
                marks[m>>6]|=Word(1)<<(m&63);
            });
        }
        for(B i=0;i<marks.size();++i)for(Word t=marks[i];t;t&=t-1){
            B m=(i<<6)|__builtin_ctzll(t);
            gather_group<false>(src,index,row,m,m&(all>>1),(m>>(n-1))<<1,p,d,out);
        }
        return out;
    }
    void odd(){
        int a=n/2;
        shared=opt.reflect&&equal(board.begin(),board.begin()+a,board.rbegin());
        vector<Word> first=sweep(true,true),other;
        if(!shared)other=sweep(false);
        const auto& input=shared?first:other;
        outer=first.size();
        vector<Word>().swap(aux);
        Directory index(*this,first);
        vector<Word> top,bottom;
        auto started=Timer::now();
        for(size_t i=0,j;i<input.size();i=j){
            B m=markof(input[i]);top.clear();bottom.clear();
            B l=(m<<1)&all,r=m>>(n-1);
            for(j=i;j<input.size()&&markof(input[j])==m;++j){
                Word w=input[j];B c=dataof(w);
                // The shared sweep has one more row in its budget. Narrow
                // only the top view. The predecessor directory stays intact.
                if(!shared||admissible(a,0,c,l,r,col[c]))top.push_back(w);
            }
            if(top.empty())continue;
            gather_group<true>(first,index,board[a],m,r,l,a+1,0,bottom);
            nonzero+=bottom.size();maxbatch=max(maxbatch,I(bottom.size()));
            if(!bottom.empty())cross(top.data(),top.size(),bottom.data(),bottom.size(),pc(m)%2?-1:1);
        }
        meet_s+=chrono::duration<double>(Timer::now()-started).count();
    }

    void fast(){
        if(opt.exact)memo.assign(1u<<(2*n-2),0);
        hist.assign(all+1,0);present.assign(all+1,0);
        for(B x=0;x<64;x++)for(B y=0;y<64;y++)if(!(x&y))compatible[x]|=Word(1)<<y;
        if((n&1)&&!opt.whole&&opt.exact){odd();return;}
        reuse=opt.reflect&&n%2==0&&equal(board.begin(),board.begin()+n/2,board.rbegin());
        vector<Word> a=sweep(false),storage;
        if(!reuse)storage=sweep(true);
        const auto& b=reuse?a:storage;
        auto started=Timer::now();
        vector<size_t> start;
        if(reuse){
            start.assign((1u<<(2*n-2))+1,0);
            for(Word w:b)++start[markof(w)+1];
            partial_sum(start.begin(),start.end(),start.begin());
        }
        for(size_t i=0,j=0;i<a.size();){
            B m=markof(a[i]);size_t q=i+1,r;while(q<a.size()&&markof(a[q])==m)++q;
            I sign=pc(m)%2?-1:1;
            if(reuse){
                B u=swapmark(m);if(u<m){i=q;continue;}
                if(u!=m)sign*=2;
                j=start[u];r=start[u+1];
            }else{
                while(j<b.size()&&markof(b[j])<m)++j;
                r=j;while(r<b.size()&&markof(b[r])==m)++r;
            }
            if(j<r)cross(a.data()+i,q-i,b.data()+j,r-j,sign);
            i=q;j=r;
        }
        meet_s+=chrono::duration<double>(Timer::now()-started).count();
    }

    void run(){
        if(mode==0&&!opt.legacy){fast();return;}
        if(projected && opt.quota)quota_init();
        if(projected)for(B S=0;S<=all;S++)meet(S);
        else meet(all);
    }
};
static void single(int n,int mode,istream *in,bool stats){
    if(n<1||n>13||(n==13&&(mode!=0||opt.legacy))||mode<0||mode>4)throw runtime_error("n=1..12 and mode=0..4, or n=13 in compact mode 0");
    vector<B> b(n,(1u<<n)-1);
    if(in)for(int p=0;p<n;p++){
        string row;
        if(!(*in>>row)||int(row.size())!=n||row.find_first_not_of(".#")!=string::npos)
            throw runtime_error("invalid board");
        for(int c=0;c<n;c++)if(row[c]=='#')b[p]^=1u<<c;
    }
    auto start=chrono::steady_clock::now();
    Solve s(n,mode,move(b));s.run();
    if(stats&&in){string extra;if(*in>>extra)throw runtime_error("extra data");}
    cout<<n<<" "<<mode;
    for(auto x:s.ans)cout<<" "<<decimal(x);
    cout<<'\n';
    if(stats)cerr<<"expanded="<<s.expanded<<" peak="<<s.peak<<" sent="<<s.sent
        <<" rejected_past="<<s.badPast<<" rejected_other="<<s.badFuture
        <<" rejected_columns="<<s.badFit<<" join_pairs="<<s.pairs<<" zetas="<<s.zetas
        <<" rejected_quota="<<s.rejected_quota<<" reuse="<<s.reuse<<" groups="<<s.groups<<" probes="<<s.probes<<" hits="<<s.hits
        <<" shared="<<s.shared<<" outer="<<s.outer<<" lookups="<<s.lookups<<" readouts="<<s.readouts
        <<" rawlast="<<s.rawlast<<" last_nz="<<s.nonzero<<" maxbatch="<<s.maxbatch
        <<" join_s="<<s.meet_s<<" sort_s="<<s.sort_s<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<'\n';
}
static int read_number(const string& token){
    size_t used=0;
    int x=stoi(token,&used);
    if(used!=token.size())throw runtime_error("invalid integer");
    return x;
}
int main(int argc,char** argv){
    try{
        ios_base::sync_with_stdio(false);cin.tie(nullptr);
        while(argc>1){
            string arg=argv[argc-1];
            if(arg=="--full-layer")opt.whole=true;
            else if(arg=="--check-last")opt.checklast=true;
            else if(arg=="--quota")opt.quota=true;
            else if(arg=="--legacy")opt.legacy=true;
            else if(arg=="--intervals")opt.exact=false;
            else if(arg=="--two")opt.reflect=false;
            else if(arg=="--old-join")opt.oldjoin=true;
            else break;
            --argc;
        }
        if(argc==2&&string(argv[1])=="--batch"){
            string n,mode;
            while(cin>>n){
                if(!(cin>>mode))throw runtime_error("expected mode");
                single(read_number(n),read_number(mode),&cin,false);
            }
            if(!cin.eof())throw runtime_error("invalid input");
        }else if(argc==3||argc==4){
            ifstream f;
            if(argc==4)f.open(argv[3]);
            single(read_number(argv[1]),read_number(argv[2]),argc==4?&f:nullptr,true);
        }else throw runtime_error("usage: centro n mode [board] | centro --batch");
        return 0;
    }catch(const exception& e){cerr<<e.what()<<'\n';return 2;}
}
