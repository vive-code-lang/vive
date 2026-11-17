# Use the stock FFmpeg compiler/linker flags, including its x86 PIC choice.
$(CHECK_BIN): $(CHECK_SOURCE) $(CHECK_LIB) $(CHECK_OBJECTS) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -I"$(dir $(CHECK_LIB))" -c "$(CHECK_SOURCE)" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$@.o" $(CHECK_OBJECTS) "$(CHECK_LIB)" $(FF_EXTRALIBS))
