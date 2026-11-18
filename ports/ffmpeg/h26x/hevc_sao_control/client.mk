sao_oracle := $(dir $(lastword $(MAKEFILE_LIST)))check_pixels.c

hevc-sao-ctb-check: $(sao_oracle) $(VIVE_SAO_LIBRARY) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(sao_oracle)" -o $@.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) $@.o "$(VIVE_SAO_LIBRARY)" $(FF_EXTRALIBS))
