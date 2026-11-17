/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Public layout descriptors, failed allocation state and exact truncated text. */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/channel_layout.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"

static void number(int64_t n)
{
    fwrite(&n, sizeof(n), 1, stdout);
}

static void image(const AVChannelLayout *l)
{
    number(l->order);
    number(l->nb_channels);
    number((intptr_t)l->opaque);
    if (l->order != AV_CHANNEL_ORDER_CUSTOM) {
        number(l->u.mask);
        return;
    }
    number(l->u.map != NULL);
    if (l->u.map)
        for (int i = 0; i < l->nb_channels; i++) {
            number(l->u.map[i].id);
            fwrite(l->u.map[i].name, 1, sizeof(l->u.map[i].name), stdout);
            number((intptr_t)l->u.map[i].opaque);
        }
}

static void queries(const AVChannelLayout *l)
{
    static const enum AVChannel ids[] = { AV_CHAN_NONE, AV_CHAN_FRONT_LEFT, AV_CHAN_FRONT_RIGHT,
        AV_CHAN_UNKNOWN, AV_CHAN_UNUSED, AV_CHAN_AMBISONIC_BASE, AV_CHAN_AMBISONIC_BASE + 7, (enum AVChannel)63 };
    static const char *const name[] = { "", "@", "FL@", "@spot", "FR@spot", "AMBI0", "USR0x16", "FL@long-name-123456789" };
    number(av_channel_layout_check(l));
    number(av_channel_layout_ambisonic_order(l));
    number(av_channel_layout_subset(l, UINT64_MAX));
    for (unsigned i = 0; i < sizeof(ids) / sizeof(*ids); i++) {
        number(av_channel_layout_channel_from_index(l, i));
        number(av_channel_layout_index_from_channel(l, ids[i]));
    }
    for (unsigned i = 0; i < sizeof(name) / sizeof(*name); i++) {
        number(av_channel_layout_index_from_string(l, name[i]));
        number(av_channel_layout_channel_from_string(l, name[i]));
    }
    for (unsigned n = 0; n <= 19; n++) {
        char text[23];
        memset(text, 0xa5, sizeof(text));
        number(av_channel_layout_describe(l, text + 1, n));
        fwrite(text, 1, sizeof(text), stdout);
    }
}

static void retypes(const AVChannelLayout *source)
{
    for (unsigned order = 0; order < 5; order++)
        for (unsigned flags = 0; flags < 4; flags++) {
            AVChannelLayout copy = {0};
            assert(!av_channel_layout_copy(&copy, source));
            int status = av_channel_layout_retype(&copy, order, flags);
            number(status);
            image(&copy);
            number(av_channel_layout_compare(source, &copy));
            av_channel_layout_uninit(&copy);
        }
}

static void parse(const char *text)
{
    AVChannelLayout l = {0};
    l.opaque = (void *)(uintptr_t)33;
    errno = EINTR;
    int rc = av_channel_layout_from_string(&l, text);
    number(rc);
    number(errno);
    image(&l);
    if (rc == 0) {
        queries(&l);
        retypes(&l);
    }
    av_channel_layout_uninit(&l);
}

static void named(void)
{
    static const enum AVChannel ids[] = { AV_CHAN_NONE, AV_CHAN_UNKNOWN, AV_CHAN_UNUSED, AV_CHAN_BINAURAL_RIGHT,
        AV_CHAN_AMBISONIC_BASE, AV_CHAN_AMBISONIC_END, (enum AVChannel)63, (enum AVChannel)-8,
        (enum AVChannel)INT_MIN, (enum AVChannel)INT_MAX };
    static const char *const labels[] = { "", "USR", "USR-0", "USR0x", "USR0xb", "AMBI+0x3ff!",
        "AMBI0x400", "AMBI-9223372036854775809", "USR18446744073709551616", "UNSD", "NONE", "UNK", "fL" };
    for (unsigned i = 0; i < sizeof(labels) / sizeof(*labels); i++) {
        errno = EINTR;
        number(av_channel_from_string(labels[i]));
        number(errno);
    }
    for (unsigned i = 0; i < sizeof(ids) / sizeof(*ids); i++)
        for (unsigned n = 0; n <= 19; n++) {
            char buf[23];
            memset(buf, 0xa5, sizeof(buf));
            number(av_channel_name(buf + 1, n, ids[i]));
            fwrite(buf, 1, sizeof(buf), stdout);
            memset(buf, 0xa5, sizeof(buf));
            number(av_channel_description(buf + 1, n, ids[i]));
            fwrite(buf, 1, sizeof(buf), stdout);
        }
}

static void failures(void)
{
    AVChannelLayout a = {0}, b = {0};
    assert(!av_channel_layout_from_string(&a, "FR@spot+FL@long-name-123456789"));
    a.opaque = (void *)(uintptr_t)7;
    a.u.map[0].opaque = (void *)(uintptr_t)3;
    assert(!av_channel_layout_copy(&b, &a));
    b.u.map[1].id = AV_CHAN_UNKNOWN;
    image(&a);
    image(&b);
    av_max_alloc(1);
    number(av_channel_layout_copy(&b, &a));
    image(&a);
    image(&b);
    number(av_channel_layout_custom_init(&b, 5));
    image(&b);
    AVChannelLayout native = AV_CHANNEL_LAYOUT_STEREO;
    native.opaque = (void *)(uintptr_t)73;
    number(av_channel_layout_retype(&native, AV_CHANNEL_ORDER_CUSTOM, 0));
    image(&native);
    av_max_alloc(INT_MAX);
    av_channel_layout_uninit(&b);
    number(av_channel_layout_copy(&a, &a));
    image(&a);
    av_channel_layout_uninit(&a);
}

int main(void)
{
    static const char *const layouts[] = { "", "20c", "20C", "0", "-1", "+0x8000000000000000",
        "077", "0xffffffffffffffff", "0xfffffffffffffffff", " 3 channels", "0x3C", "5.1(side)",
        "fr", "FL+FR+", "FL@some\\+name+FR@spot", "FL@'an + alias' +FR", "FR+FL+FR",
        "AMBI0@center+FR", "ambisonic 2+FL+FR", "ambisonic 0+UNK@spot+UNSD",
        "ambisonic 0+ambisonic 0", "ambisonic 1+2C", "ambisonic ", "ambisonic 00+",
        "ambisonic  -1", "ambisonic 46340", "ambisonic 0x2", "2 channels(FL+FR)",
        "2channels (FR@spot+FL)", "3 channels (FL+FR)", "2 channels (FL+FR) after",
        "2 channels (FL+FR", "2 channels ()", "USR2147483648", "UNK+UNK", "FL+USR63" };
    named();
    for (unsigned i = 0; i < sizeof(layouts) / sizeof(*layouts); i++)
        parse(layouts[i]);
    failures();
    return ferror(stdout);
}
