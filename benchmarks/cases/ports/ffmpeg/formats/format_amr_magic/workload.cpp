#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);const Byte magic[]={'#','!','A','M','R'};Word score=0;
    require(f(magic,5,&score)&&score==100 && f(magic,4,&score)&&!score,"AMR signature");
    return measure(s,[&](Word){return f(magic,5,&score)+score;});
}
