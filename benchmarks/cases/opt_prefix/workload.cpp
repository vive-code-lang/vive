#include "opt_driver.hpp"
namespace bench {
using opt::Word;
using Fn = bool (*)(const Word *, std::size_t, Word *);
static Word oracle(const std::vector<Word>& input) { Word sum=0, result=0; std::vector<Word> partial;
    for (std::size_t i=1;i<input.size();++i) { sum+=input[i]; partial.push_back(sum); }
    for (auto it=partial.rbegin();it!=partial.rend();++it) result=result*33 ^ *it;
    return result; }
Sample exercise(void *symbol, const Settings &s) {
    auto fn = reinterpret_cast<Fn>(symbol);
    std::array<std::vector<Word>,8> corpus;
    for (std::size_t i=0;i<corpus.size();++i) {
        auto &v=corpus[i]; v=opt::words(257,s.seed+i); v[0]=256;
        const auto original=v;
        Word out=0;
        require(fn(v.data(),v.size(),&out) && out==oracle(v) && original==v,"owned digest or caller mutation");
    }
    Word bad[] = {5,2,7}, untouched=91;
    require(!fn(bad,3,&untouched) && untouched==91 && bad[1]==2 && bad[2]==7,"short header published partial result");
    require(!fn(nullptr,0,&untouched) && untouched==91,"empty owner admitted");
    return measure(s,[&](Word i){ const auto &v=corpus[i%8]; Word out; require(fn(v.data(),v.size(),&out),"valid owner refused"); return out; });
}
} // namespace bench
