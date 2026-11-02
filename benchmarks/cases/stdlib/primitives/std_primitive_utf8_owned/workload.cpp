#include "text_corpus.hpp"
using namespace primitive;

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Owned = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Word, Word, Word *);
    auto owned = reinterpret_cast<Owned>(symbol);
    auto text = text_corpus(settings.shape, settings.seed);
    std::vector<Byte> dest(text_size+2, 0xa5);
    Word answer = 0;
    auto call = [&](Word index) { return owned(text.data(), text_size, dest.data(),
                                               dest.size()-1, index, 1, &answer); };
    for (Word i = 0; i < 16; ++i) {
        require(call(i) && answer == 4*text_size + text.boundary(i), "owned UTF-8 boundary");
        require(std::equal(text.data(), text.data()+text_size, dest.begin()+1)
                && dest.front() == 0xa5 && dest.back() == 0xa5, "owned UTF-8 copy");
    }
    require(!owned(text.data(), text_size, dest.data(), text_size, 0, 1, &answer),
            "owned copy accepted a short destination");
    return measure(settings, [&](Word i) {
        call(i & 15);
        return answer + dest[1 + (i & 15)];
    });
}
