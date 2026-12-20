def main() -> None:
    x: int = 5
    y: int = 3
    s: int = x + y
    assert s == 8, "addition"
    p: int = x * y
    assert p == 15, "multiplication"

if __name__ == "__main__":
    main()
