#include "mixed.hpp"
using namespace fit;
int main(){
    omp_set_dynamic(0);omp_set_num_threads(2);
    // Exact decision boundaries, including a seed for which the absolute test
    // alone would accept a zero correction.
    Q tiny=abs_limit(60);
    require(tiny<abs_limit(1)&&allowed(1,tiny)==tiny/4096&&allowed(1,tiny)<tiny,"relative branch");
    require(allowed(1,1)==abs_limit(1)&&allowed(1,0)==0&&allowed(1,-1)==0,"absolute or indeterminate");
    for(int count:{3,4,9,10}){
        m=2;n=count;N=(3*n-1)/2;B=256;S=Z(1)<<B;
        mpf_set_default_prec(B+96);nodes(n,false);
        Profile src{1,2,8,vector<V>(3,V{8,4,2})};
        auto u=lift(src);
        for(int i=0;i<6;i++)for(int j=0;j<=4;j++){
            Q a=0,z(j,4);z.canonicalize();
            for(int k=n-1;k>=0;k--)a=a*z+frac(u.c[i][k],S);
            Q t=(i%2+z)/2;
            require(a==1+t/2+t*t/4,"dyadic split");
        }
        for(auto& row:u.c){row.assign(n,0);row[0]=S;}
        GridCheck check;
        auto y=check.read(u);
        for(int i=0;i<6;i++)for(int j=0;j<n;j++){
            // For a=h=1, R-1=0 and Q-1=1-t.
            Q expected=0;if(i>=m)expected=1-(i-m+frac(grid[j],S))/(2*m);
            require(abs(frac(y.raw[i*n+j],S)-expected)<=check.pad,"signed samples");
        }
        auto t=GridCheck{};
        V zero(3*m*n);
        Gate g{t,u,u,0,allowed(1,y.lo)};
        require(g.test(zero).defect>=y.lo&&g.tau<y.lo,"idle proposal admitted");
        Q a=frac(1,Z(1)<<36);
        V step=zero;
        for(int i=0;i<3*m;i++)step[i*n]=S>>36;
        Trial s=g.test(step);
        // For constant direction a, the frozen row residual is 4a and
        // the diagonal residual is (1-t)(1+4a)+a.
        Q r=(1-frac(grid.back(),4*S))*(1+4*a)+a;
        Q exact=(1-frac(grid.back(),4*S))*(1+a)*(1+a)*(1+a)*(1+a)+a;
        require(s.b.lo<=exact+check.pad&&exact<=s.b.hi+check.pad,"perturbed nonlinear residual");
        // Remainder on the constant profile is at most 7a^2. The gate
        // adds 384a^2 to the nonlinear residual, even on this simple case.
        require(s.defect>=r-check.pad&&s.defect<=r+391*a*a+2*check.pad,"Taylor bound");
        bool caught=false;grid.front()=grid.back();
        try {GridCheck invalid;}catch(const runtime_error&){caught=true;}
        require(caught,"duplicate roots admitted");
    }
    // Geometry and signed integration above the default mesh budget.
    // Constant synthetic factors only, unrelated to the digits of alpha.
    for(int count:{128,256}){
        m=count;n=2;N=2;B=192;S=Z(1)<<B;
        mpf_set_default_prec(B+96);nodes(n,false);
        Profile unit{m,1,S,vector<V>(3*m,V{S,0})};
        GridCheck c; auto y=c.read(unit);
        for(int i=0;i<3*m;i++)for(int j=0;j<n;j++){
            Q expected=0;if(i>=m)expected=1-(i-m+frac(grid[j],S))/(2*m);
            require(abs(frac(y.raw[i*n+j],S)-expected)<=c.pad,"large mesh");
        }
    }
    cout<<"Mixed bounds, zero update, exact splits, signed residuals, Taylor error and duplicate roots passed.\n";
}
