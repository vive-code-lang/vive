/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "lv2_host.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Test {
    unsigned count, growth, saves, frees, allocations, connects, runs, sends, requests;
    int refuse_growth, refuse_string, refuse_frame, refuse_props;
    const char *uris[2];
    uint64_t freed, sent, start, next, rate;
} Test;
static Test t;
static const uint64_t exhausted = (uint64_t)(int64_t)-12, end = (uint64_t)(int64_t)-541478725;

bool vlu_uri_equal(uint64_t table, uint64_t i, uint64_t raw, uint64_t *equal)
{
    *equal = !strcmp(t.uris[i], (const char *)(uintptr_t)raw);
    return true;
}
bool vlu_uri_grow(uint64_t table, uint64_t count)
{
    assert(count == t.count);
    ++t.growth;
    return !t.refuse_growth;
}
bool vlu_uri_save(uint64_t table, uint64_t i, uint64_t raw, uint64_t next)
{
    ++t.saves;
    if (t.refuse_string) return false;
    assert(i == t.count && next == i + 1);
    t.uris[i] = (const char *)(uintptr_t)raw;
    t.count = next;
    return true;
}
static uint64_t map(const char *text)
{
    uint64_t id;
    assert(vive_lv2_uri_map(1, (uintptr_t)text, t.count, &id));
    return id;
}
static void uri_cases(void)
{
    uint64_t i;
    t.refuse_growth = 1;
    assert(map("a") == 0);
    t.refuse_growth = 0;
    assert(map("a") == 1 && map("a") == 1 && t.growth == 2 && t.saves == 1);
    t.refuse_growth = 1;
    assert(map("b") == 1 && t.saves == 1);
    t.refuse_growth = 0; t.refuse_string = 1;
    assert(map("b") == 1 && t.count == 1 && map("a") == 1);
    t.refuse_string = 0;
    assert(map("b") == 2 && t.count == 2);
    assert(vive_lv2_uri_index(2, 0, &i) && i == 2);
    assert(vive_lv2_uri_index(2, UINT32_MAX, &i) && i == 2);
    assert(vive_lv2_uri_index(2, 1, &i) && i == 0);
    assert(vive_lv2_uri_index(2, 2, &i) && i == 1);
}

bool vlu_get_audio(uint64_t host, uint64_t count, uint64_t *raw)
{
    assert(count == 19);
    t.allocations++;
    *raw = 42;
    return !t.refuse_frame;
}
bool vlu_copy_props(uint64_t src, uint64_t dst) { assert(src == 21 && dst == 42); return !t.refuse_props; }
bool vlu_free_audio(uint64_t raw) { ++t.frees; t.freed = raw; return true; }
bool vlu_run(uint64_t host, uint64_t n) { assert(n == 19); ++t.runs; return true; }
bool vlu_send(uint64_t host, uint64_t raw, uint64_t *status)
{
    ++t.sends; t.sent = raw; *status = (uint64_t)(int64_t)-72; return true;
}
bool vlu_request_input(uint64_t host, uint64_t *status) { ++t.requests; *status = 17; return true; }
bool vlu_stamp(uint64_t host, uint64_t raw, uint64_t rate, uint64_t pts, uint64_t next)
{
    assert(raw == 42); t.start = pts; t.next = next; t.rate = rate; return true;
}
bool vlu_sequences(uint64_t host, uint64_t capacity) { assert(capacity == 9624); ++t.connects; return true; }
/* The registered fixture exercises real ports. Zero-port probes isolate ownership. */
bool vlu_port(uint64_t h, uint64_t i, uint64_t *p) { abort(); }
bool vlu_class(uint64_t h, uint64_t p, uint64_t k, uint64_t *b) { abort(); }
bool vlu_connect_plane(uint64_t h, uint64_t i, uint64_t f, uint64_t c) { abort(); }
bool vlu_connect_atom(uint64_t h, uint64_t i, uint64_t input) { abort(); }
bool vlu_connect_control(uint64_t h, uint64_t i) { abort(); }
bool vlu_no_direction(uint64_t h, uint64_t i) { abort(); }

static void frames(void)
{
    uint64_t status;
    t = (Test){.refuse_frame=1};
    assert(vive_lv2_frame(1, 21, 0, 1, 1, 0, 19, exhausted, &status) && status == exhausted);
    assert(t.allocations == 1 && t.frees == 1 && t.freed == 21 && !t.connects && !t.runs && !t.sends);
    t = (Test){.refuse_props=1};
    assert(vive_lv2_frame(1, 21, 0, 1, 2, 1, 19, exhausted, &status) && (int64_t)status == -72);
    assert(t.allocations == 1 && t.frees == 1 && t.freed == 21 && t.runs == 1 && t.sent == 42);
    t = (Test){0};
    assert(vive_lv2_frame(1, 21, 0, 1, 0, 0, 19, exhausted, &status) && (int64_t)status == -72);
    assert(!t.allocations && !t.frees && t.connects == 1 && t.sent == 21);
    t = (Test){.refuse_frame=1};
    assert(vive_lv2_request(1, 1, 0, 4, 19, 1, 8000, end, exhausted, &status) && status == 17);
    assert(t.requests == 1 && !t.allocations);
    assert(vive_lv2_request(1, 0, 0, 4, 19, 1, 8000, end, exhausted, &status) && status == end);
    assert(!t.allocations);
    assert(vive_lv2_request(1, 0, 0, 42, 19, UINT64_MAX, 8000, end, exhausted, &status) && status == exhausted);
    assert(t.allocations == 1 && !t.runs && !t.sends && !t.next);
    t.refuse_frame = 0;
    assert(vive_lv2_request(1, 0, 0, 42, 19, UINT64_MAX, 8000, end, exhausted, &status) && (int64_t)status == -72);
    assert(t.start == 42 && t.next == 61 && t.rate == 8000 && t.runs == 1 && t.sends == 1 && t.sent == 42);
}

int main(void)
{
    uri_cases();
    frames();
    puts("URID allocation failures and reuse, frame ownership, source EOF, forwarding and allocation retry matched");
    return 0;
}
