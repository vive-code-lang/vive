// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Observe the public fixed-schema plan, including ownership of the selected names.
#define _POSIX_C_SOURCE 200809L
#include "point_plan.h"
#include "registry.h"

#include <inttypes.h>
#include <stdlib.h>

// Binding for Book { year: Int title: String }, with a synthetic version ID.
#define LAYOUT "\0\0\0\2" "bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq" "\1\4year\3\5title"
static struct collection book = {
    .schema = {.name = "Book", .name_size = 4, .bind = LAYOUT, .bind_size = sizeof(LAYOUT) - 1}
};

// Directory lookup is unreachable in fixed-schema mode.
struct collection *registry_find(struct registry *registry, const uint8_t *key, size_t size) {
    abort();
}

static uint8_t wire[VIVE_POINT_REQUEST_PLAN_MAX];
static uint64_t written;

static void name(struct point_name part) {
    uintptr_t offset = (uintptr_t)part.data - (uintptr_t)wire;
    if (offset > written || part.size > written - offset) {
        fputs("{\"ownership\":\"external\"}", stdout);
        return;
    }
    fputs("{\"ownership\":\"input\",\"text\":\"", stdout);
    for (size_t i = 0; i < part.size; i++) {
        unsigned b = part.data[i];
        if (b >= ' ' && b <= '~' && b != '"' && b != '\\')
            putchar((int)b);
        else
            printf("\\u%04x", b);
    }
    fputs("\"}", stdout);
}

static void observe(struct point_plan *plan) {
    size_t count;
    fputs(",\"errors\":[", stdout);
    enum point_plan_status status = point_plan_validate(plan, NULL, &book, stdout, &count);
    printf("],\"validation\":%d,\"error_count\":%zu", status, count);
    if (status != POINT_PLAN_VALID) return;
    fputs(",\"source\":", stdout);
    name(plan->source);
    fputs(",\"response\":", stdout);
    name(plan->response);
    printf(",\"resolved\":%s,\"flags\":%u,\"offset\":%" PRIu64 ",\"limit\":%" PRIu64,
           plan->collection == &book ? "true" : "false", (unsigned)plan->flags, plan->offset, plan->limit);
    if (!(plan->flags & (VIVE_POINT_ROOT_SCAN | VIVE_POINT_ROOT_EMPTY_ID))) {
        fputs(",\"doc_id\":", stdout);
        name((struct point_name){plan->doc, 40});
    }
    fputs(",\"fields\":[", stdout);
    for (size_t i = 0; i < plan->field_count; i++) {
        const struct point_field *field = &plan->fields[i];
        if (i) putchar(',');
        fputs("{\"response\":", stdout);
        name(field->response);
        fputs(",\"source\":", stdout);
        name(field->source);
        printf(",\"ordinal\":%zu,\"selection\":%" PRIu64 "}", (size_t)field->ordinal, field->selection);
    }
    putchar(']');
}

static void inspect(const uint8_t *body, size_t size) {
    uint8_t work[VIVE_POINT_REQUEST_WORK_MAX];
    uint64_t status;
    if (!vive_graphql_point_request(body, size, work, sizeof(work), wire, sizeof(wire), &written, &status)) {
        puts("{\"request\":null}");
        return;
    }
    printf("{\"request\":%" PRIu64, status);
    if (status == VIVE_POINT_REQUEST_READY) {
        struct point_plan plan = {0};
        if (point_plan_open(&plan, wire, written)) {
            fputs(",\"open\":true", stdout);
            observe(&plan);
            free(plan.fields);
        } else {
            fputs(",\"open\":false", stdout);
        }
    }
    puts("}");
}

// One complete JSON request and response per line.
int main(void) {
    char *body = NULL;
    size_t capacity = 0;
    ssize_t n;
    while ((n = getline(&body, &capacity, stdin)) >= 0) {
        if (n && body[n - 1] == '\n') --n;
        inspect((const uint8_t *)body, (size_t)n);
        fflush(stdout);
    }
    free(body);
    return ferror(stdin) || ferror(stdout);
}
