#include "bench.hpp"
#include <vector>
namespace bench {
Sample exercise(void *symbol,const Settings &s) {
    const bool affine = s.shape.substr(0,6) == "affine";
    const std::size_t n = s.shape.substr(s.shape.find('-')+1) == "tail" ? 23 : 256;
    std::vector<std::uint32_t> x(n), y(n), expected(n);
    auto state = static_cast<std::uint32_t>(s.seed);
    for (std::size_t i=0;i<n;++i) {state=1664525*state+1013904223;x[i]=state;y[i]=state^(i+37);}
    const auto initial=y;
    auto transform=reinterpret_cast<void (*)(std::uint32_t*,std::size_t,std::uint32_t,std::uint32_t)>(symbol);
    auto axpy=reinterpret_cast<void (*)(std::uint32_t*,const std::uint32_t*,std::size_t,std::uint32_t)>(symbol);
    auto apply=[&] {
        if(affine) transform(y.data(),n,13,7);
        else axpy(y.data(),x.data(),n,13);
    };
    for(std::size_t i=0;i<n;++i) expected[i]=affine ? 13*initial[i]+7 : initial[i]+13*x[i];
    apply();require(y==expected,"incorrect transformed lane");y=initial;
    return measure(s,[&](std::uint64_t i){apply();return y[i%n];});
}
}
