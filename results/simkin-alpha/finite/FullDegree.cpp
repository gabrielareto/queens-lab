// Recompute the moment and dual inputs without reducing polynomial degrees.
// This diagnostic is separate from the solver and never optimizes a profile.
#include "verify.hpp"
int main(int argc, char **argv) {
    require(argc==2,"pass data/alpha129.txt");
    omp_set_dynamic(0);
    omp_set_num_threads(4);
    const auto p=read_profile(argv[1]);
    require(p.m==64 && p.k==53 && p.D==(Z(1)<<320),"profile dimensions or scale");
    const auto r=verify::enclose(p,528,true);
    cout<<"U "<<r.U<<"\nV "<<r.V<<"\ndual_lower "<<r.lo<<"\ndual_upper "<<r.dual_upper<<"\n";
}
