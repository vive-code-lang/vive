#include <cstdint>
#include <deque>
#include <utility>
#include <vector>

using Word = std::uint64_t;

template<class Make, class Read, class Mark>
bool run(Word n, Word mode, Word *out, Make make, Read read, Mark mark) {
    mark(0);
    {
        std::deque<decltype(make(n))> q;
        for (Word i=0; i<n; ++i) q.push_back(make(i));
        mark(1);
        for (Word i=0; i<(n/4)*mode; ++i) {
            auto item=std::move(q.front());
            q.pop_front();
            q.push_back(std::move(item));
        }
        mark(2);
        q.push_back(make(n));
        mark(3);
        Word h=0;
        for (Word i=0; i<=n; ++i) {
            if ((i&1)==0) {
                auto item=std::move(q.front());
                q.pop_front();
                h=read(h,item);
            } else {
                auto item=std::move(q.back());
                q.pop_back();
                h=read(h,item);
            }
        }
        *out=h;
    }
    mark(4);
    return true;
}

template<class Mark>
bool wrap_words(Word n, Word mode, Word *out, Mark mark) {
    return run(n,mode,out,[](Word x){return x;},[](Word h,Word x){return h*33+x;},mark);
}

extern "C" bool run_wrap_words(Word n, Word mode, Word *out) {
    return wrap_words(n,mode,out,[](Word){});
}

extern "C" bool run_wrap_owners(Word n, Word mode, Word *out) {
    return run(n,mode,out,[](Word x){return std::vector<Word>{x,x^90};},
        [](Word h,const auto& x){return (h*33+x[0])*33+x[1];},[](Word){});
}
