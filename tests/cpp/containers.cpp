#include <array>
#include <span>
#include <vector>
//@ requires i < 4u
//@ returns a[i] + a.size() + a[0]
unsigned pick(const std::array<unsigned,4>& a,unsigned i){return a[i]+a.size()+a.front();}
//@ requires i < 4u
//@ returns a[i]+a[3]
unsigned view(std::span<const unsigned,4> a, unsigned i){return a[i]+a.back();}
//@ returns a.empty()?0u:a.size()
unsigned sizes(const std::vector<unsigned>& a){return a.empty()?0u:a.size();}
//@ returns x+y
unsigned work(unsigned x,unsigned y) {
 std::vector<unsigned> data;
 data.push_back(x); data.push_back(y); unsigned z=data.back(); data.pop_back();
 return data[0]+z;
}
//@ requires i < a.size() && i < 8u
//@ returns a[i]
unsigned prefix(const std::vector<unsigned>& a,unsigned i) {return a[i];}
int main(){
    std::array<unsigned,4> a{1,3,5,7};
    std::span<const unsigned,4> b(a);
    std::vector<unsigned> v;
    if(sizes(v)!=0u) return 1;
    v.push_back(7u);
    v.push_back(9u);
    for (unsigned i=0; i<4; ++i) {
        if (pick(a,i)!=2*i+6 || view(b,i)!=2*i+8) return 2;
    }
    return sizes(v)!=2u || work(5u,7u)!=12u || prefix(v,0u)!=7u || prefix(v,1u)!=9u;
}
