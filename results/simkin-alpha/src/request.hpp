Z pow10(unsigned n) { Z z; mpz_ui_pow_ui(z.get_mpz_t(),10,n); return z; }
bool digits(const string& s){
    return !s.empty() && s.size()<=1000 && s.find_first_not_of("0123456789")==string::npos;
}
Q parse(const string& s) {
    if(s.rfind("1e-",0)==0 && digits(s.substr(3)) && s.size()<=7) {
        auto n=stoul(s.substr(3));
        if(n<=1000) return Q(1,pow10(n));
    }
    auto j=s.find('/');
    if(j!=string::npos && digits(s.substr(0,j)) && digits(s.substr(j+1))){
        Z num(s.substr(0,j),10),den(s.substr(j+1),10);
        if(num>0 && den>0) {Q q(num,den); q.canonicalize(); return q;}
    }
    throw invalid_argument("use 1e-p (p=0..1000) or a positive fraction a/b");
}
