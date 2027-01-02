#include "common.hpp"
int main(){
    for (int count: {80,214}){
        auto r=gauss(count,528);
        for (auto const& [x,w]:r) cout<<count<<" "<<x<<" "<<w<<"\n";
    }
}
