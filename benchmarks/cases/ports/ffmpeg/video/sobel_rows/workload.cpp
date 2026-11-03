// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>

namespace bench {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Kernel = bool (*)(const Byte *,size_t,const Byte *,size_t,const Byte *,size_t,Byte *,size_t,
                        Word,Word,Word,Word,Word);

template<size_t N> static std::array<Byte,N> input(const char *name) {
    std::array<Byte,N> data{};
    std::ifstream file(name, std::ios::binary);
    require(static_cast<bool>(file.read(reinterpret_cast<char *>(data.data()), N)), "Sobel row corpus");
    return data;
}

Sample exercise(void *symbol, const Settings &s) {
    auto run = reinterpret_cast<Kernel>(symbol);
    constexpr size_t width=1920, interior=width-2, rows=4;
    auto gray = input<rows*3*width>("rows.input");
    auto stock = input<rows*interior>("rows.stock");
    std::array<Byte,interior+1> out{};
    auto row = [&](size_t i) {
        const auto top = gray.data()+i*3*width;
        return run(top,width,top+width,width,top+2*width,width,out.data(),interior,
                   0,1,2,0x3f600000,0xbf000000);
    };
    for (size_t i=0; i<rows; ++i) {
        out.fill(199);
        require(row(i) && out.back()==199 && std::equal(out.begin(),out.end()-1,stock.begin()+i*interior),
                "Sobel differs from stock FFmpeg");
    }
    return measure(s,[&](Word call) {
        require(row((call+s.seed)%rows), "Sobel refused a complete row");
        return out[call%interior];
    });
}
}
