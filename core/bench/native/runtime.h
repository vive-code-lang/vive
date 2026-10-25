#ifndef VIVE_NATIVE_RUNTIME_H
#define VIVE_NATIVE_RUNTIME_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct vive_node;

struct vive_row {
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
    struct vive_node *saved;
    struct vive_node *receipts;
};

void vive_init(struct vive_row *rows, size_t count);
bool vive_allocate(struct vive_row *row, uint64_t count);
void vive_release(struct vive_row *row);
void vive_forget_saved(struct vive_row *row);
void vive_save(struct vive_row *row, uint64_t value);
bool vive_restore(struct vive_row *row, uint64_t *out);
bool vive_fork(bool (*left)(struct vive_row *), bool (*right)(struct vive_row *),
             struct vive_row *all, size_t cut);
void vive_parallel(void *(*work)(void *), void *left, void *right);

extern bool vive_branch;
extern bool vive_cancel, vive_ack, vive_delivered, vive_channel_io_ok;
bool vive_config(int argc, char **argv);
void vive_report_rows(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots);
void vive_report(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots);

#endif
