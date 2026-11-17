# Link a provider differential with an independent, configured FFmpeg build.
$(CHECK_OUT): $(CHECK_SOURCE) $(CHECK_LIB) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -I"$(dir $(CHECK_LIB))" -c "$(CHECK_SOURCE)" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$@.o" "$(CHECK_LIB)" $(FF_EXTRALIBS))
