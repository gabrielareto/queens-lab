"""Instrument a temporary copy of the full-degree checker for the 129-digit witness."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parent
profile = root / 'data/alpha129.txt'
assert hashlib.sha256(profile.read_bytes()).hexdigest() == "f7976ea6385387be7f8b5f9dc77a867c0c66baa782622ea7d5bf3e5832566188"
src = (root/'src/verify.hpp').read_text()
def replace(marker, value):
    global src
    if src.count(marker) != 1:
        raise RuntimeError("mismatched source marker")
    src = src.replace(marker, value)
replace("namespace verify {", """namespace verify {
Z unit;
void save(const char* section, int j, const Q& x) {
    cout << section << " " << j << " " << floorQ(x*unit) << "\\n";
}""")
replace("int nx=X.size();", "V means(2*M), squares(2*M); int nx=X.size();")
replace("else {a+=e;b+=e*e;}", """else {
                a+=e;b+=e*e;
                int v=2*i+(z/nx);
                Z ew=e*X[node].second, ew2=ew*e;
                #pragma omp critical
                {means[v]+=ew; squares[v]+=ew2;}
            }""")
replace("require(square>=E", """require(accumulate(means.begin(),means.end(),Z(0))==
            accumulate(first.begin(),first.end(),Z(0)),"first moment mismatch");
    require(accumulate(squares.begin(),squares.end(),Z(0))==
            accumulate(second.begin(),second.end(),Z(0)),"second moment mismatch");
    for(int j=0;j<2*M;j++){
        if(!f)save("r",j,frac(means[j],den*S));
        save(f?"p2":"r2",j,frac(squares[j],den*den*S));
    }
    require(square>=E""")
replace("auto [x,y]=logs(p.c[i],p.D);", """auto [x,y]=logs(p.c[i],p.D);
        require((y-x)*unit < 1,"log rounding");
        Q target=(x+y)/2;
        if(i>=m)for(int j=0;j<=k;j++)target-=frac(p.c[i][j],p.D*(j+1));
        save(i<m?"la":"lh",i<m?i:i-m,target);""")
src += r"""
int main(int argc, char **argv){
    require(argc==2,"pass a profile");
    omp_set_dynamic(0);
    omp_set_num_threads(4);
    mpz_ui_pow_ui(verify::unit.get_mpz_t(),10,144);
    auto r=verify::enclose(read_profile(argv[1]),528,true);
    cerr<<"U "<<r.U<<"\nV "<<r.V<<"\ndual_lower "<<r.lo<<"\ndual_upper "<<r.dual_upper<<"\n";
}
"""
with TemporaryDirectory() as tmp:
    cpp = Path(tmp)/'pieces.cpp'
    cpp.write_text(src)
    exe = Path(tmp)/'pieces'
    subprocess.run(['g++','-std=c++17','-O3','-fopenmp','-I'+str(root/'src'),
                    str(cpp),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
    data = subprocess.run([str(exe), str(profile)],check=True,capture_output=True)
    diag, _, totals = data.stderr.partition(b'\n')
    print(diag.decode(),file=sys.stderr)
    if totals != (here/'full.txt').read_bytes():
        raise RuntimeError("original rational totals differ")
    if len(data.stdout.splitlines()) != 704:
        raise RuntimeError("wrong number of pieces")
    sys.stdout.buffer.write(data.stdout)
