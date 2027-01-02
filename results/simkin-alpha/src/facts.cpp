// Match the externally checked bounds to the hypotheses in finite/Transport.lean.
#include "verify.hpp"
#include "request.hpp"
int main(int argc,char** argv){
    require(argc==2,"supply the generated 64/53 witness");
    omp_set_dynamic(0);omp_set_num_threads(3);
    auto p=read_profile(argv[1]);
    require(p.m==64&&p.k==53,"expected 64/53");
    auto r=verify::enclose(p,528);
    const Z D("194400102260000149077907968640643615844077869593230107492567634699201175166418460701286627306834922594922011724503140696455606094");
    require(r.cell_min>=Q(77,1000)&&r.slack_min>=Q(173,1000),"minimum");
    require(r.U<=frac(99,pow10(132))&&r.V<=frac(5,pow10(138)),"squares");
    require(r.mean_abs<=frac(1,pow10(68)),"mean");
    require(r.lo>=frac(1000*D+641,pow10(131))&&r.dual_upper<=frac(1000*D+643,pow10(131)),"dual");
    require(r.hi<frac(1000*D+800,pow10(131)),"gap");
    cout<<"D "<<D<<"\nU "<<r.U<<"\nV "<<r.V<<"\ne "<<r.mean_abs<<"\na "<<r.cell_min<<"\nb "<<r.slack_min
        <<"\ndual_lower "<<r.lo<<"\ndual_upper "<<r.dual_upper<<"\ninterval_upper "<<r.hi
        <<"\nAll rational bounds for the conditional transport pass.\n";
}
