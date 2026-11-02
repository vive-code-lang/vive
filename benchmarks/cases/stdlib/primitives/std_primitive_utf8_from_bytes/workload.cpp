#include "text_corpus.hpp"
using namespace primitive;

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Convert = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Word, Word, Word *);
    auto convert = reinterpret_cast<Convert>(symbol);
    auto text = text_corpus(settings.shape, settings.seed);
    Word action = 0, cut = text_size/2, expected = text_size*8;
    std::size_t length = text_size;
    if (settings.shape == "from-bytes-invalid-tail") {
        text.data()[text_size-1] = 255;
        expected = (text_size-1)*8+2;
    } else if (settings.shape == "into-bytes-mixed") { action = 1; expected = length; }
    else if (settings.shape == "truncate-mixed") { action = 2; length = cut; expected = cut*2; }
    else if (settings.shape == "truncate-refused-mixed") { action = 2; cut += 2; expected = length*2+1; }
    else if (settings.shape == "pop-two-byte") { action = 3; length -= 2; expected = 0xf1; }
    else if (settings.shape == "clear-ascii") { action = 4; length = 0; expected = 0; }
    std::vector<Byte> output(text_size+1,0xa5), wanted = output;
    std::copy_n(text.data(),length,wanted.data());
    Word answer = 0;
    auto call = [&] { return convert(text.data(),text_size,output.data(),text_size,action,cut,&answer); };
    require(call() && answer == expected && output == wanted, "owned text result and bytes");
    return measure(settings, [&](Word) { call(); return answer+output[0]; });
}
