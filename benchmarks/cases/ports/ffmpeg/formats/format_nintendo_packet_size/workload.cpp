// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    using Fn = bool (*)(Word, Word, Word *, Word *, Word *, Word *);
    auto plan = reinterpret_cast<Fn>(symbol);
    struct Packet { Word width, channels, total; };
    const std::array<Packet,5> packets{{{8192,6,49376}, {8192,2,16464}, {7095,2,14270},
                                        {8192,1,8236}, {6549,1,6593}}};
    std::array<Word,4> out{};
    auto call = [&](Word width, Word channels) {
        return plan(width, channels, &out[0], &out[1], &out[2], &out[3]);
    };
    for (const auto &p : packets) {
        require(call(p.width, p.channels) && out == std::array<Word,4>{
                p.total, p.width*p.channels, 32*p.channels, 4*p.channels}, "Nintendo ADPCM plan differs");
    }
    require(call(2147483603,1) && out[0] == INT32_MAX, "maximum Nintendo packet");
    auto saved = out;
    require(!call(2147483604,1) && !call(8192,0) && !call(8192,257) && out == saved,
            "Nintendo rejected size changed a result");
    require(!plan(8192,2,&out[0],&out[0],&out[2],&out[3]) && out == saved,
            "Nintendo overlapping output words");
    return measure(settings,[&](Word i) {
        const auto &p=packets[(settings.seed+i)%packets.size()];
        const bool ok = call(p.width, p.channels);
        return ok + out[0] + out[1] + out[2] + out[3];
    });
}
