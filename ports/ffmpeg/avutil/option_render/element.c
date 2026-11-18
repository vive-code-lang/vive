/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Build twice with OPT_SOURCE pointing at each configured tree's opt.c.
 * Including the translation unit exercises the private renderer at arbitrary
 * capacities and reaches AV_OPT_TYPE_CONST, which av_opt_get skips by name. */
#include OPT_SOURCE
#include <fenv.h>

static void print_element(enum AVOptionType kind, int64_t constant, const void *value, size_t cap)
{
    AVOption option = { .type = kind, .default_val.i64 = constant };
    uint8_t scratch[512] = { 0 }, *text = scratch;
    int ret = opt_get_elem(&option, &text, cap, value, 0);
    printf("%d %zu %d %s %s\n", kind, cap, ret,
           text == scratch ? "scratch" : text ? "owned" : "null",
           cap && text ? (char *)text : "");
    if (text != scratch)
        av_free(text);
}

int main(void)
{
    uint64_t state = 1;
    double value = 1.0000005;
    int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    AVChannelLayout layout = { 0 };

    for (int i = 0; i < 4096; i++) {
        state = state * UINT64_C(6364136223846793005) + 1;
        int64_t duration = state;
        print_element(AV_OPT_TYPE_DURATION, 0, &duration, 25);
    }
    for (size_t cap = 0; cap < 24; cap++)
        print_element(AV_OPT_TYPE_CONST, INT64_MIN, NULL, cap);
    for (size_t i = 0; i < sizeof(modes) / sizeof(*modes); i++) {
        fesetround(modes[i]);
        for (size_t cap = 0; cap < 13; cap++)
            print_element(AV_OPT_TYPE_DOUBLE, 0, &value, cap);
    }
    if (av_channel_layout_custom_init(&layout, 32) < 0)
        return 1;
    for (int i = 0; i < layout.nb_channels; i++) {
        layout.u.map[i].id = AV_CHAN_UNKNOWN;
        snprintf(layout.u.map[i].name, sizeof(layout.u.map[i].name), "speaker%d", i);
    }
    for (size_t cap = 1; cap <= 128; cap++)
        print_element(AV_OPT_TYPE_CHLAYOUT, 0, &layout, cap);
    av_channel_layout_uninit(&layout);
    return 0;
}
