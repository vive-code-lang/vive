// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "vive_run.abi.h"
#include "vive_verify.abi.h"
#include "vive_scale.abi.h"
#include "vive_direct.abi.h"
#include <assert.h>
#include <dlfcn.h>

int main(int argc, char **argv) {
    assert(argc == 2);
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    assert(lib);
    const vive_scale_type *table = dlsym(lib, "vive_scale");
    assert(table);

    const vive_scale_state left = {.field_factor = 14};
    const vive_scale_state right = {.field_factor = 7};
#define METHOD_FROM(reader, name) (reader)->call_##name
    const vive_scale_type other = {VV_METHODS_vv_obj_module_15_decoder_2e_vive_Decoder(METHOD_FROM, table)};
#undef METHOD_FROM
    const vive_scale_view a = {&left, table}, b = {&right, &other};
    const uint64_t *factor;
    const uint8_t *keys;
    size_t count;
    assert(table->call_fields(&left, &factor, &keys, &count));
    assert(factor == &left.field_factor && keys == left.field_keys.data && count == 3);
    const uint8_t data[] = {19, 25, 0};
    uint64_t out = 0;
    assert(vive_run(&a, data, sizeof data, &out) && out == 42);
    assert(vive_run(&b, data, sizeof data, &out) && out == 21);
    assert(vive_verify(&a, data, sizeof data, 3));
    assert(!vive_verify(&a, data, sizeof data, 4));
    assert(!vive_verify(&a, NULL, 0, 0));
    assert(vive_direct(&left, data, sizeof data, &out) && out == 42);

    // Refusal by the byte reader, rejection by the predicate, then overflow.
    assert(!vive_run(&b, NULL, 0, &out) && out == 42);
    vive_scale_state limit = {.field_factor = 2};
    const vive_scale_view limited = {&limit, table};
    assert(!vive_run(&limited, data, sizeof data, &out) && out == 42);
    limit.field_factor = UINT64_MAX;
    assert(!vive_run(&limited, data, sizeof data, &out) && out == 42);
    vv_obj_module_15_decoder_2e_vive_Counter total = {0}, row = {0};
    assert(table->call_accumulate(&left, &total, &row, 1, &out));
    assert(total.field_value == 14 && row.field_value == 14 && out == 14);
    assert(!table->call_accumulate(&right, &total, &row, 0, &out));
    assert(total.field_value == 21 && row.field_value == 14 && out == 14);
    return dlclose(lib);
}
