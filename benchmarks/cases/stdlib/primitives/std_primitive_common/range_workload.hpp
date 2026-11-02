#pragma once
#include "bench.hpp"
#include <cstring>
#include <vector>

namespace ranges {
using Byte = std::uint8_t; using Word = std::uint64_t;
inline bench::Sample exercise(void *symbol, const bench::Settings &settings, bool fill) {
    using Operation = bool (*)(Byte *, std::size_t, Word, Word, Word, Word *);
    auto operation = reinterpret_cast<Operation>(symbol);
    auto dash = settings.shape.find('-');
    auto direction = settings.shape.substr(0,dash);
    auto n = std::stoul(std::string(settings.shape.substr(dash+1)));
    std::vector<Byte> data(2*n+24);
    for (std::size_t i = 0; i < data.size(); ++i) data[i] = i*17+(i>>4)+settings.seed;
    Word answer = 0;
    auto offsets = [&](Word i) {
        std::size_t src = (i&7)+1, dst = src;
        if (direction == "left") --dst;
        else if (direction == "right") ++dst;
        else if (direction == "disjoint") dst += n+8;
        return std::pair{src,dst};
    };
    auto call = [&](Word i, std::vector<Byte> &bytes, bool oracle) {
        auto [src,dst] = offsets(i);
        const auto value = static_cast<Byte>(17*i+37);
        if (fill) {
            if (oracle) std::memset(bytes.data()+dst,value,n);
            else return operation(bytes.data(),bytes.size(),dst,n,value,&answer);
        } else {
            bytes[src+(direction == "left" ? n-1 : 0)] = value;
            if (oracle) std::memmove(bytes.data()+dst,bytes.data()+src,n);
            else return operation(bytes.data(),bytes.size(),src,dst,n,&answer);
        }
        return true;
    };
    auto expected = data;
    for (Word i = 0; i < 8; ++i) {
        call(i,expected,true);
        bench::require(call(i,data,false) && answer == n && expected == data, "byte range contents");
    }
    bench::require(!operation(data.data(),data.size(),data.size()+1,1,1,&answer) && data == expected,
                   "out-of-range transfer changed bytes");
    return bench::measure(settings,[&](Word i) {
        call(i,data,false); auto dst = offsets(i).second;
        return answer+data[dst]+data[dst+n/2]+data[dst+n-1];
    });
}
}
