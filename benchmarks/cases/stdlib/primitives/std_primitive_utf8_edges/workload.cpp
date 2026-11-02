#include "bench.hpp"
#include <string>
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Edge = bool (*)(const Byte *, std::size_t, const Byte *, std::size_t, Byte *, std::size_t,
                          Word, Word, Word, Word, Word, Word *);
    auto edge = reinterpret_cast<Edge>(symbol);
    const Word op = settings.shape.find("starts-with") == 0 ? 0 : settings.shape == "ends-with-long" ? 1 :
                    settings.shape == "strip-prefix" ? 2 : settings.shape == "strip-suffix" ? 3 : 4;
    std::string body(256,'a');
    for (std::size_t i = 0; i < body.size(); ++i) body[i] = 'A'+(i+settings.seed)%23;
    std::string raw = "###"+body;
    std::string key = op%2 ? body.substr(body.size()-41) : body.substr(0,41);
    if (settings.shape == "starts-with-aligned" || settings.shape == "starts-with-shifted") key = body;
    if (settings.shape == "starts-with-mismatch") key.back() = '~';
    Word from = settings.shape == "starts-with-aligned" ? 3 : 1;
    std::string pattern = std::string(from,'_')+key+"!";
    Word first = op == 4 ? 127 : 3, expected = settings.shape == "starts-with-mismatch" ? 0 : 1;
    std::vector<Byte> output(64+raw.size()+1,0xa5), wanted = output;
    if (op == 2 || op == 3) {
        auto rest = op == 2 ? body.substr(key.size()) : body.substr(0,body.size()-key.size());
        expected = rest.size()+1;
        std::copy(rest.begin(),rest.end(),wanted.begin()+64);
    } else if (op == 4) {
        Word tail = raw.size()-first;
        expected = ((first*257+raw.size())*257+tail)*257+tail;
        std::copy(raw.begin(),raw.end(),wanted.begin());
    }
    Word answer = 0;
    auto call = [&] {
        return edge(reinterpret_cast<const Byte *>(raw.data()),raw.size(),
                    reinterpret_cast<const Byte *>(pattern.data()),pattern.size(),output.data(),output.size(),
                    first,raw.size(),from,from+key.size(),op,&answer);
    };
    require(call() && answer == expected && output == wanted, "UTF-8 edge result and bytes");
    return measure(settings, [&](Word) { call(); return answer+output[64]; });
}
