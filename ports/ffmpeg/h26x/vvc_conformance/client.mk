vvc_fdis_source := $(dir $(lastword $(MAKEFILE_LIST)))picture_hash.c
$(FDIS_CLIENT): $(vvc_fdis_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$@.o" $(FF_EXTRALIBS))
