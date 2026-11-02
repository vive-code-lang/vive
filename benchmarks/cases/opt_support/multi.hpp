#pragma once
#include "view.hpp"
#include <array>
#include <utility>
namespace opt {
template<std::size_t V,std::size_t N>
bool multi(const std::array<std::pair<const void*,std::size_t>,V>& views,
           const std::array<uint64_t*,N>& results) {
    for (auto [base,length]:views) if (!valid(base,length)) return false;
    for (std::size_t i=0;i<N;++i) {
        if (!valid(results[i],8)) return false;
        for (auto [base,length]:views) if (!disjoint(base,length,results[i],8)) return false;
        for (std::size_t j=0;j<i;++j) if (!disjoint(results[i],8,results[j],8)) return false;
    }
    return true;
}
}
