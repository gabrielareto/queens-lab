#include "solve.hpp"
#include <random>
using namespace fit;
void test_action(int panels,int degree,bool dense){
    auto seed=read_profile(panels<16?"data/seed.txt":"data/candidate32.txt");
    m=panels;n=degree+1; B=320; S=Z(1)<<B; N=(3*n-1)/2;
    fit::gauss.clear();wt.clear();
    for(auto& [x,w]: ::gauss(N,B)){fit::gauss.push_back(x);wt.push_back(w);}
    Solver op(seed);
    int d=op.dim;
    mt19937 gen(20270102);
    Dv J(dense?size_t(d)*d:0),out(d);
    if(dense)eval(J.data(),out.data());
    for(int trial=0;trial<(dense?4:1);trial++){
        Dv v(d);
        for(int j=0;j<d;j++){
            v[j]=ldexp(int(gen()%8193)-4096,-16);
            if((trial==1 && j>=m*n)||(trial==2 && j<m*n))v[j]=0;
            if(trial==3)v[j]=(j==d-1);
        }
        auto before=omp_get_wtime();
        auto jv=op.jac.apply(v);
        double t=omp_get_wtime()-before;
        cout<<"m="<<m<<" k="<<degree<<" nvar="<<d<<" trial="<<trial<<" Jv_peak="<<peak(jv)
            <<" Jv_wall="<<t<<" dense_bytes="<<8ULL*d*d;
        require(peak(jv)>0,"zero derivative");
        if(dense){
            Dv delta(d);
            for(int i=0;i<d;i++){
                double z=0;
                for(int j=0;j<d;j++)z+=J[size_t(i)*d+j]*v[j];
                delta[i]=jv[i]-z;
            }
            double err=peak(delta)/peak(jv);
            cout<<" relative_dense="<<err;require(err<1e-11,"dense Jacobian mismatch");
            if(trial==0){
                Dv plus(d),minus(d);auto c0=C;
                for(int s:{1,-1}){
                    for(int i=0;i<d;i++)C[i]=c0[i]+Z(ldexp(v[i]*s,B-18));
                    eval(nullptr,(s>0?plus:minus).data());
                }
                C=c0;
                for(int i=0;i<d;i++)delta[i]=jv[i]-ldexp(plus[i]-minus[i],17);
                double fd=peak(delta)/peak(jv);
                cout<<" relative_centered="<<fd;require(fd<1e-8,"finite difference mismatch");
            }
        }
        cout<<"\n";
    }
}
int main(int argc,char** argv){
    omp_set_dynamic(0);omp_set_num_threads(2);
    if(argc==1){
        test_action(4,8,true);test_action(4,33,true);test_action(8,21,true);
        cout<<"12 dense products and 3 centered differences passed.\n";
    } else{
        int q=stoi(argv[1]);require(q==32||q==64,"use 32 or 64");test_action(q,53,false);
    }
}
