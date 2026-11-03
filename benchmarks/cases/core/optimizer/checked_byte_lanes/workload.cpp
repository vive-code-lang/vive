// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>

namespace bench {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Kernel = bool (*)(const Byte *, size_t, const Byte *, size_t, Byte *, size_t, Word, Word, Word, Word, Word);

Sample exercise(void *symbol, const Settings &s) {
    auto run = reinterpret_cast<Kernel>(symbol);
    constexpr size_t length = 8192;
    std::array<Byte,length> a{}, b{}, output{}, expected{};
    for (size_t i = 0; i < length; ++i) {
        a[i] = (17*i + 3) % 64;
        b[i] = (31*i + 7) % 64;
    }
    size_t prefix = length;
    if (s.shape == "middle") { prefix = length/2; a[prefix] = 77; }
    if (s.shape == "first") { prefix = 0; a[0] = 252; b[0] = 11; }
    expected.fill(199);
    for (size_t i = 0; i < prefix; ++i) expected[i] = a[i] + b[i];
    auto invoke = [&] { return run(a.data(),length,b.data(),length,output.data(),length,0,0,0,length,77); };
    output.fill(199);
    require(invoke() == (prefix == length) && output == expected, "checked sum prefix or outcome");
    const auto input = a;
    require(!run(a.data(),length,b.data(),length,a.data(),length,0,0,0,length,77) && a == input,
            "overlap changed input before refusal");
    return measure(s, [&](Word i) {
        require(invoke() == (prefix == length), "timed checked sum outcome");
        return output[i % length];
    });
}
}
