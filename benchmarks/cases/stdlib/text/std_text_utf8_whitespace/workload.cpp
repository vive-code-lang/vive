#include "fixture.hpp"
#include <fstream>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Kernel=bool(*)(const Byte*,std::size_t,Byte*,std::size_t,Word,Word,Word,Word*);
    auto kernel=reinterpret_cast<Kernel>(symbol);
    auto shape=text_shape(settings.shape);
    constexpr std::array<std::string_view,15> actions{
        "ascii-forward","ascii-reverse","ascii-alternating","ascii-trim-start","ascii-trim-end","ascii-trim",
        "lines-forward","lines-reverse","lines-alternating","unicode-forward","unicode-reverse","unicode-alternating",
        "unicode-trim-start","unicode-trim-end","unicode-trim"};
    constexpr std::array<std::string_view,13> kinds{
        "spaces","solid","dense","unicode","vertical","edges","wide-space","lf","crlf","blank","long-line","unicode-lines","stray-cr"};
    constexpr std::array<std::string_view,13> patterns{
        " \t\r\n\f","a","x ","é\u00a0 x\v中\t","\vx\v\t"," ","中\u1680é\u2003ß\u2028🙂\u3000",
        "x\n","x\r\n","\n","q","é🙂\r\n中\u2028\n","a\rb\n\r\n"};
    auto op=text_index(shape.action,actions),kind=text_index(shape.input,kinds);
    auto view=repeated(patterns[kind],shape.bytes/patterns[kind].size());
    if (shape.input=="edges") view[shape.bytes/2]='x';
    auto raw="abcde"+view+"xyz";
    std::vector<Byte> frame(9*(view.size()+1)+16,165);
    std::ifstream oracle("oracle.tsv");
    std::string name;
    Word expected=0,digest=0;
    bool found=false;
    while (oracle>>name>>expected>>digest) if (name==settings.shape) { found=true;break; }
    require(found,"missing whitespace output oracle");
    auto call=[&](Word mode) {
        Word value=0;
        require(kernel(reinterpret_cast<const Byte *>(raw.data()),raw.size(),frame.data(),frame.size(),
                       5,5+view.size(),mode,&value),"whitespace receiver refused");
        return value;
    };
    return marked_text(settings,[&]{return call(op);},call,[&](Word value){
        Word actual=0;
        for (Byte byte : frame) actual=actual*257+byte;
        require(value==expected && actual==digest,"whitespace score or complete byte frame differs");
    });
}
