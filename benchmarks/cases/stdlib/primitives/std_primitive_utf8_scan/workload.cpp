#include "text_corpus.hpp"
using namespace primitive;

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Scan = bool (*)(const Byte *, std::size_t, Word *);
    auto scan = reinterpret_cast<Scan>(symbol);
    auto text = text_corpus(settings.shape, settings.seed);
    Word expected = text_size * 8;
    if (settings.shape == "scan-invalid-tail") {
        text.data()[text_size-1] = 0xff;
        expected = (text_size-1) * 8 + 2;
    } else if (settings.shape == "scan-truncated") {
        text.data()[text_size-2] = 0xf0;
        text.data()[text_size-1] = 0x90;
        expected = (text_size-2) * 8 + 1;
    } else if (settings.shape == "scan-invalid-first") {
        text.data()[0] = 0xff;
        expected = 2;
    }
    Word answer = 0;
    require(scan(text.data(), text_size, &answer) && answer == expected, "UTF-8 validation result");
    return measure(settings, [&](Word) {
        scan(text.data(), text_size, &answer);
        return answer;
    });
}
