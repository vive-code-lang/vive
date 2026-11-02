#include "corpus.hpp"
#include <string_view>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word *,Word *,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);std::vector<Frame<5>> lines;
    auto add=[&](std::string_view text,Word kind,Word pts=0,Word span=0,Word effect=0){
        const bool eol=!text.empty()&&(text.back()=='\n'||text.back()=='\r');
        lines.push_back({{text.begin(),text.end()},{text.size()-eol,kind,pts,span,effect}});};
    auto padded=[&](std::string_view prefix,std::size_t bytes,Word kind){
        std::string row(prefix);row.append(bytes-prefix.size()-1,'x');row.push_back('\n');add(row,kind);};
    // The 20 physical FATE lines, followed by the reader's final empty call.
    add("[INFORMATION]\n",5);padded("[TITLE]",23,4);padded("[AUTHOR]",25,4);
    padded("[SOURCE]",24,4);padded("[FILEPATH]",26,4);padded("[DELAY]",10,4);padded("[COMMENT]",25,4);
    add("[END INFORMATION]\n",6);add("[SUBTITLE]\n",6);
    padded("[COLF]",46,3);
    add("00:01:00.10,00:02:00.20\n",2,60100,60100);padded("",7,1);padded("",7,1);add("\n",0,0,0,1);
    add("00:02:00.30,00:03:00.40\n",2,120300,60100);padded("[br]",22,1);padded("",14,1);
    add("[SIZE]20\n",3);add("00:03:04.12,00:03:10.20\n",2,184120,6080);padded("",15,1);
    if(s.shape=="styled"){add("[FONT]Arial\n",3);add("[STYLE]bold\n",3);add("[comment][FONT]Arial\n",3);}
    add("",0,0,0,1);
    return parse(s,lines,[&](const auto &r,const auto &o){return f(r.bytes.data(),r.bytes.size(),UINT64_MAX,o[0],o[1],o[2],o[3],o[4]);});
}
