#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

extern void ec_require(bool);
extern bool ec_open_file(uint64_t, uint64_t *);
extern bool ec_open_pair(uint64_t, uint64_t *, uint64_t *);
extern bool ec_take_file(uint64_t, uint64_t *);
extern bool ec_take_pair(uint64_t, uint64_t, uint64_t *);

typedef struct { uint64_t fd; } HeldFile;
typedef struct { uint64_t send, recv; } SocketPair;
#include "file-or-pair.h"
#include "word-or-choice.h"

#ifdef OBSERVE_ALLOC
static size_t allocations;
extern void *__real_malloc(size_t), *__real_calloc(size_t, size_t), *__real_realloc(void *, size_t);
void *__wrap_malloc(size_t n) { ++allocations; return __real_malloc(n); }
void *__wrap_calloc(size_t n, size_t size) { ++allocations; return __real_calloc(n, size); }
void *__wrap_realloc(void *ptr, size_t n) { ++allocations; return __real_realloc(ptr, n); }
size_t ec_control_aux(void) { return allocations; }
size_t ec_control_layout(unsigned field) {
    if (field == 0) return sizeof(FileOrPair);
    if (field == 1) return _Alignof(FileOrPair);
    return sizeof(((FileOrPair *)0)->payload);
}
size_t ec_outer_layout(void) { return sizeof(WordOrChoice); }
#endif

static FileOrPair produce(uint64_t arm, uint64_t tag) {
    if (arm == 0) {
        HeldFile file;
        ec_require(ec_open_file(tag, &file.fd));
        return FileOrPair_left(file);
    }
    SocketPair pair;
    ec_require(ec_open_pair(tag, &pair.send, &pair.recv));
    return FileOrPair_right(pair);
}

static uint64_t consume(FileOrPair value) {
    HeldFile file;
    SocketPair pair;
    uint64_t word;
    if (FileOrPair_take(value, &file, &pair) == 0)
        ec_require(ec_take_file(file.fd, &word));
    else
        ec_require(ec_take_pair(pair.send, pair.recv, &word));
    return word;
}

bool vive_escape_two(uint64_t a, uint64_t b, uint64_t x, uint64_t y, uint64_t *out) {
#ifdef OBSERVE_ALLOC
    allocations = 0;
#endif
    FileOrPair first = produce(a, x);
    FileOrPair second = produce(b, y);
    uint64_t tail = consume(second);
    *out = consume(first) * 257 + tail;
    return true;
}

uint64_t ec_nested(unsigned use_resource, unsigned arm, uint64_t tag) {
    WordOrChoice outer = use_resource ? WordOrChoice_right(produce(arm, tag)) : WordOrChoice_left(tag);
    uint64_t word;
    FileOrPair inner;
    if (WordOrChoice_take(outer, &word, &inner) != 0) word = consume(inner);
    return word;
}

