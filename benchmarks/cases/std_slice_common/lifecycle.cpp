#include "historical.cpp"
extern "C" bool ENTRY(Word n, Word mode, Word *out) {
    auto *state = state_make(n,mode);
    Word sum = 0;
    for (const auto& cell : state->data) {
#if OWNER
        sum += cell.data[0];
#else
        sum += cell;
#endif
    }
    Word digest = 0;
    bool ok = state_query(state,mode,&digest);
    state_drop(state);
    *out = sum*33 + digest;
    return ok;
}
