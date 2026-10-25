#ifndef COLANG_NATIVE_RUNTIME_H
#define COLANG_NATIVE_RUNTIME_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct co_node;

struct co_row {
    union {
        uint64_t word;
        struct {
            uint64_t *cells;
            uint64_t length;
            uint64_t epoch;
        } owner;
    } v;
    uint64_t bank;
    uint64_t next;
    struct co_node *saved;
    struct co_node *receipts;
};

void co_init(struct co_row *rows, size_t count);
bool co_allocate(struct co_row *row, uint64_t count);
void co_release(struct co_row *row);
void co_forget_saved(struct co_row *row);
void co_save(struct co_row *row, uint64_t value);
bool co_restore(struct co_row *row, uint64_t *out);
bool co_fork(bool (*left)(struct co_row *), bool (*right)(struct co_row *),
             struct co_row *all, size_t cut);

extern bool co_branch;
bool co_config(int argc, char **argv);
void co_report(bool success, struct co_row *rows, size_t count, const unsigned char *word_slots);

#endif
