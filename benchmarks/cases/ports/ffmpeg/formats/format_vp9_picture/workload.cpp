// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "pictures.hpp"
#include <iterator>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    using Fn = bool (*)(const std::uint8_t *, std::size_t, Word *, Word *);
    const auto classify = reinterpret_cast<Fn>(symbol);
    const bool real = settings.shape == "real";
    const auto *bytes = real ? real_bytes : classes_bytes;
    const auto *pictures = real ? real_pictures : classes_pictures;
    const auto count = real ? std::size(real_pictures) : std::size(classes_pictures);
    Word profile = 0, key = 0;
    for (std::size_t i = 0; i < count; ++i) {
        const auto &p = pictures[i];
        const auto *data = bytes + p.offset;
        const bool admitted = p.size && (data[0] & 0x38u) != 0x38u;
        profile = 0xe4a8937d22;
        key = 0x9b7e2e11a4;
        require(classify(data, p.size, &profile, &key) == admitted, "VP9 packet admission");
        require(admitted ? (profile == static_cast<Word>(p.profile) && key == static_cast<Word>(p.key))
                         : (profile == 0xe4a8937d22 && key == 0x9b7e2e11a4), "VP9 original parser fields");
    }
    Word saved = profile;
    require(!classify(bytes, 1, &profile, &profile) && profile == saved, "VP9 overlapping results");
    require(!classify(bytes, 268435392, &profile, &key) && profile == saved, "VP9 oversized input");
    return measure(settings, [&](Word i) {
        const auto &p = pictures[(settings.seed + i) % count];
        const bool ok = classify(bytes + p.offset, p.size, &profile, &key);
        return ok ? 1 + 2 * profile + key : 0;
    });
}
