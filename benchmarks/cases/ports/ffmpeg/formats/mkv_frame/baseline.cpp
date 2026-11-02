#include "packet.h"
#include "views.hpp"

extern "C" bool cpp_mkv_frame(uint64_t block, uint64_t data, uint64_t size,
                              uint64_t padding, uint64_t emit, uint64_t *out) {
    if (!format::admit(format::out(out))) return false;
    if (!emit) {
        if (!block) vmkf_free(data);
        *out = 0;
        return true;
    }
    uint64_t ref;
    if (block) {
        if (!vmkf_share(block, &ref)) return false;
    } else if (!vmkf_adopt(data, size+padding, &ref)) {
        vmkf_free(data);
        return false;
    }
    *out = ref;
    return true;
}
