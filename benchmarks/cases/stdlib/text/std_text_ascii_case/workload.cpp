#include "fixture.hpp"
bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Kernel = bool(*)(const Byte *, std::size_t, Word, Word *);
    auto kernel = reinterpret_cast<Kernel>(symbol);
    auto shape = text_shape(settings.shape);
    constexpr std::array<std::string_view,4> actions{"lower", "upper", "copy-lower", "copy-upper"};
    constexpr std::array<std::string_view,5> kinds{"lowercase","uppercase","mixed","unicode","accented"};
    constexpr std::array<std::string_view,5> pieces{"abcdefghijklmnopqrstuvwxyz","ABCDEFGHIJKLMNOPQRSTUVWXYZ","aB3@","ésZ","é"};
    auto mode=text_index(shape.action,actions), kind=text_index(shape.input,kinds);
    std::string text = repeated(pieces[kind],(shape.bytes+pieces[kind].size()-1)/pieces[kind].size());
    text.resize(shape.bytes);
    if (!text.empty() && Byte(text.back())==0xc3) text.back()='!';
    Word expected=1;
    for (Byte byte : text) {
        if ((mode&1) && byte>='a' && byte<='z') byte -= 32;
        if (!(mode&1) && byte>='A' && byte<='Z') byte += 32;
        expected=expected*33+byte;
    }
    auto call=[&](Word action) {
        Word out=0;
        require(kernel(reinterpret_cast<const Byte *>(text.data()),text.size(),action,&out),"ASCII conversion refused");
        return out;
    };
    return marked_text(settings,[&]{return call(mode);},call,[&](Word result){require(result==expected,"wrong ASCII conversion");});
}
