// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <random>
#include <vector>

namespace bench {
Sample exercise(void *symbol, const Settings &s) {
    using Lookup = bool (*)(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t);
    auto lookup = reinterpret_cast<Lookup>(symbol);
    constexpr size_t n = 4096;
    const size_t width = s.shape.back() - '0';
    const size_t rows = s.shape.substr(0,4) == "wide" ? 1 : 256;
    const size_t count = n / rows;
    const size_t pitch = count + (s.shape.substr(0,6) == "padded" ? 5 : 0);
    std::array<uint8_t,n> keys;
    std::vector<uint8_t> src((rows-1)*pitch+count);
    std::vector<uint8_t> table(256*width), dst(n*width+2), expected;
    std::mt19937_64 random(s.seed);
    for (auto &v : keys) v = random();
    for (auto &v : table) v = random();
    keys[0] = 0;
    keys.back() = 255;
    for (size_t r = 0; r < rows; ++r)
        std::copy_n(keys.begin()+r*count,count,src.begin()+r*pitch);
    for (auto key : keys)
        for (size_t b = 0; b < width; ++b) expected.push_back(table[key*width+b]);

    auto run = [&](size_t input, size_t table_bytes, size_t output) {
        return lookup(src.data(),input,table.data(),table_bytes,width,rows,count,pitch,dst.data()+1,output);
    };
    auto check = [&](size_t input, size_t table_bytes, size_t output, size_t written) {
        std::fill(dst.begin(),dst.end(),0xa5);
        require(run(input,table_bytes,output) == (written == n),"lookup status");
        require(dst.front() == 0xa5 && dst.back() == 0xa5,"lookup exceeded output");
        for (size_t i = 0; i < expected.size(); ++i)
            require(dst[i+1] == (i < width*written ? expected[i] : 0xa5),"lookup bytes");
    };
    check(src.size()-1,table.size(),n*width,0);
    check(src.size(),table.size(),n*width-1,n-count);
    check(src.size(),table.size()-1,n*width,std::find(keys.begin(),keys.end(),255) - keys.begin());
    check(src.size(),table.size(),n*width,n);
    return measure(s,[&](uint64_t i) {
        require(run(src.size(),table.size(),n*width),"lookup refused");
        return dst[1+i%expected.size()];
    });
}
}
