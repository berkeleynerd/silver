"""Original Main inputs. All offsets are in bytes. No annotated replacements."""
PREFIX = b"""with Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   subtype Small is Integer range 0 .. 9;
   procedure Update (X : in out Small) is
   begin
"""
STEP = b"""      if X < 9 then
         X := (X + 1);
      end if;
"""
SUFFIX = b"""   end Update;
   Value : Small := 1;
begin
   Update (Value);
end Main;
"""


def source(count, total=None):
    if not 1 <= count <= 4:
        raise ValueError(count)
    text = PREFIX + STEP * count + SUFFIX
    if total is None:
        return text
    if total < len(text):
        raise ValueError(total)
    lines, spaces = divmod(total - len(text), 64)
    return (b" " * 63 + b"\n") * lines + b" " * spaces + text


CASES = {
    "base": source(1),
    "below": source(1, 4095),
    "edge": source(1, 4096),
    "twice": source(2, 4096),
    "four": source(4, 4096),
    "over": source(1, 4097),
    "unsafe": source(1).replace(b"X + 1", b"X + 2"),
}
