#ifndef BOOTSTRAP_CANONICAL_TRANSPORT_H
#define BOOTSTRAP_CANONICAL_TRANSPORT_H

#include <stdbool.h>
#include <stdint.h>

enum { NATURAL_SCRATCH = 4224, CANONICAL_TRANSFER_BYTES = 1208, CANONICAL_COMMAND_BYTES = 255 };
bool canonical_open(const char *path, uint8_t *command, uint8_t *transfer);
bool canonical_next(bool *replaying);
bool canonical_close(void);

#endif
