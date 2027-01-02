#include "verify.hpp"
#include "solve.hpp"
#include "request.hpp"
#include "mixed.hpp"
struct Options{
    Q eps;
    fit::Policy policy;
    string seed,save,check;
    int maxpanels=64,threads=4,steps=4,mib=32,precision=0;
    bool full=false,exact=false;
};
int integer(const string& s,int l,int h){
    require(digits(s)&&s.size()<8,"expected small nonnegative integer");
    int n=stoi(s);require(n>=l&&n<=h,"number outside supported range");return n;
}
Options options(int argc,char** argv){
    require(argc>=2,"usage: ./alpha 1e-p|a/b [--seed FILE | --check FILE] [--save FILE] [--steps N] [--threads N] [--solver-mib N] [--bits N] [--full] [--exact] [--solver auto|richardson|directed] [--gmres-cap 1..28] [--reserve-cap N] [--max-panels M]");
    Options opt;opt.eps=parse(argv[1]);
    for(int i=2;i<argc;i++){
        string a=argv[i];
        if(a=="--full"){opt.full=true;continue;}
        if(a=="--exact"){opt.exact=true;continue;}
        require(++i<argc,"option expects a value");string b=argv[i];
        if(a=="--solver"){
            require(b=="auto"||b=="richardson"||b=="directed","unknown solver");opt.policy.mode=b;
        }
        else if(a=="--gmres-cap")opt.policy.gmres=integer(b,1,28);
        else if(a=="--reserve-cap")opt.policy.cap=integer(b,0,40000);
        else if(a=="--seed")opt.seed=b;
        else if(a=="--check")opt.check=b;
        else if(a=="--save")opt.save=b;
        else if(a=="--threads")opt.threads=integer(b,1,16);
        else if(a=="--max-panels")opt.maxpanels=integer(b,1,256);
        else if(a=="--steps")opt.steps=integer(b,0,8);
        else if(a=="--matrix-mib"||a=="--solver-mib")opt.mib=integer(b,1,2048);
        else if(a=="--bits")opt.precision=integer(b,192,672);
        else throw invalid_argument("unknown option: "+a);
    }
    require(opt.seed.empty()||opt.check.empty(),"choose one input mode");
    require(opt.save.empty()||!filesystem::exists(opt.save),"refusing to overwrite witness");
    return opt;
}
string decimal(const Z& v,int places){
    string s=v.get_str();
    if(int(s.size())<=places)s.insert(0,places+1-s.size(),'0');
    s.insert(s.size()-places,".");
    return s;
}
int print_result(const verify::Result& r,const Profile& p,const Options& opt,int target){
    for(int places=max(12,target+6);places<=1050;places+=8){
        Z scale=pow10(places),lo=floorQ(r.lo*scale),hi=-floorQ(-r.hi*scale);
        if(frac(hi-lo,scale)>=opt.eps)continue;
        if(!opt.save.empty())p.write(opt.save);
        cout<<"status=success\nm="<<p.m<<" degree="<<p.k<<"\n"
            <<"lower="<<decimal(lo,places)<<"\nupper="<<decimal(hi,places)
            <<"\nwidth="<<decimal(hi-lo,places)<<"\n";
        if(opt.exact)cout<<"rational endpoints "<<r.lo<<" "<<r.hi<<"\n";
        return 0;
    }
    throw runtime_error("reporting precision exhausted");
}
double prior(const Profile& p){
    // Empirical warm start only. Never used as an error guarantee.
    if(p.m<=4)return 46;
    if(p.m<=8)return 61;
    if(p.m<=16)return 80;
    if(p.m<=32)return 103+0.38*(p.k-45);
    return 124+0.45*(p.k-45);
}
pair<int,int> next_shape(const Profile& p,double need,int mib,int maxpanels){
    auto fits=[&](int m,int k){

        return m<=maxpanels&&k<=64&&fit::workspace(m,k,omp_get_max_threads())<=1048576LL*mib;
    };
    int m=p.m,k=p.k;
    int km=max(k,m<=4?33:m<=8?37:45);
    int higher=min(64,k+8);
    bool mesh=fits(2*m,km),degree=higher>k&&fits(m,higher);
    // On the 104-digit mesh use the measured cost/width frontier.
    // These are starting choices only. Posterior tests decide success.
    if(m==32&&k==45){
        if(need<=3 && fits(32,53))return {32,53};
        if(need<=6 && fits(32,61))return {32,61};
        if(need>21 && fits(64,53))return {64,53};
    }
    if(mesh && (m<32 || need>4.0 || !degree))return {2*m,km};
    if(degree)return {m,higher};
    if(mesh)return {2*m,km};
    return {0,0};
}
int run(Options opt){
    int target=0;
    while(target<=160 && opt.eps*pow10(target)<1)++target;
    if(target>160){cerr<<"status=unmet request exceeds prototype limit\n";return 2;}
    omp_set_dynamic(0);omp_set_num_threads(opt.threads);
    bool check=!opt.check.empty(),preset=opt.seed.empty()&&!check;
    string path=check?opt.check:opt.seed;
    if(preset)path=target<=46?"data/seed.txt":target<=80?"data/candidate16.txt":"data/candidate32.txt";
    auto p=read_profile(path);
    double score=prior(p);
    bool inspect=check || !preset || target<=score || !opt.steps;
    for(int used=0;;used++){
        cerr<<"stage="<<used<<" m="<<p.m<<" k="<<p.k<<" predicted="<<score<<"\n";
        if(inspect){
            int B=opt.precision?opt.precision:max(bits(p.D)-1,16*((int(ceil(3.322*(target+6)))+82+15)/16));
            B=max(192,B);
            for(;;){
                auto r=verify::enclose(p,B,opt.full);
                Q w=r.hi-r.lo;
                cerr<<"  width_estimate="<<w.get_d()<<" U="<<r.U.get_d()<<" V="<<r.V.get_d()<<"\n";
                if(w<opt.eps)return print_result(r,p,opt,target);
                score=-log10(w.get_d());
                if(opt.precision||B+64>672||r.err*8<w)break;
                B+=64;
                cerr<<"  refine_arithmetic\n";
            }
            if(check)break;
        }
        if(used>=opt.steps)break;
        auto [m,k]=next_shape(p,target-score,opt.mib,opt.maxpanels);
        if(!m)break;
        int B=target<=90?256:target<=135?320:384;
        B=max(B,bits(p.D)-1+(p.m==m?0:p.k));
        if(B>512)break;
        cerr<<"  generate m="<<m<<" k="<<k<<" bits="<<B<<" matrix_MiB=0 solver_budget_est_MiB="<<fit::workspace(m,k,opt.threads)/1048576.<<"\n";
        auto next=fit::generate(p,m,k,B,target,used+1,opt.policy);
        // Reject obviously coarse candidates cheaply. This can only cause
        // a missed opportunity, never acceptance of a bad enclosure.
        score=-2*log10(max({next.row,10*next.diag,1.e-180}));
        p=move(next.p);
        inspect=target<=score+3 || used+1==opt.steps || !next_shape(p,target-score,opt.mib,opt.maxpanels).first;
    }
    cerr<<"status=unmet tolerance not certified within specified budget\n";return 2;
}
int main(int argc,char** argv)try{
    auto opt=options(argc,argv);double t=omp_get_wtime();
    int status=run(opt);
    cerr<<"seconds="<<omp_get_wtime()-t<<"\n";return status;
}catch(const fit::Budget& e){
    cerr<<"status=unmet "<<e.what()<<"\n";return 2;
}catch(const exception& e){
    cerr<<"status=error "<<e.what()<<"\n";return 1;
}
