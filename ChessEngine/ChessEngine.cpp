// ChessEngine.cpp : This file contains the 'main' function. Program execution begins and ends there.

#include <iostream>
#include <sstream>
#include <array>
#include <cstdlib>
#include <vector>
#include <iomanip>
#include <cassert>
#include <random>
#include <bit>
#include <format>
#include <chrono>
#include <algorithm>
#include "OpeningBook.h"
#include <unordered_map>

// Define bitboard
typedef unsigned long long  U64;
// Define Move
typedef uint16_t Move;

struct SearchResult
{
	Move move;
	int score;
};

// get/set/pop macros
#define get_bit(bitboard, square) (((bitboard) >> (square)) & 1ULL)
#define set_bit(bitboard, square) ((bitboard) |= (1ULL << (square)))
#define pop_bit(bitboard, square) (get_bit(bitboard, square) ? (bitboard) ^= (1ULL << (square)) : 0) // turns bit from 1 to 0, only if it's 1

constexpr auto MAX_MOVES = 256;
constexpr auto oneRank = 8;

constexpr auto minScore = -999999;
constexpr auto maxScore = 999999;
constexpr auto checkmateScore = -10000;
constexpr auto depth = 7; // CURRENT DEPTH (without id)
constexpr auto testDepth = 6;
constexpr auto MAX_DEPTH = 64;

int plyCounter = 0;

bool stopSearch = false;
long long nodes = 0;
constexpr long long checkInterval = 4096 - 1; // needs to be 1 less than a power of 2 for the bits to all be 1s 
std::chrono::steady_clock::time_point deadline;
constexpr int estimatedMovesRemaining = 20;

// Enumerate sides / colors
enum Color { white, black };

Color currentSideToMove = white; // This is for UCI

std::array<std::array<Move, MAX_MOVES>, MAX_DEPTH> moveStack; // Max depth 64, one array that stores moves for all depth levels
std::array<int, MAX_DEPTH> moveCountStack; // Number of moves for each depth level

constexpr std::array<int, 4> straightDirections = { -1, -oneRank, 1, oneRank };
constexpr std::array<int, 4> diagonalDirections = { -oneRank - 1, -oneRank + 1, oneRank - 1, oneRank + 1 };

std::array<std::array<Move, 2>, MAX_DEPTH> killerMoves{};

// Forward declarations 
void getPseudoLegalMoves(Color c, std::array<Move, MAX_MOVES>& moveStack, int& moveCount) noexcept;

void makeMove(Move m, Color c, int ply);
void unmakeMove(Move m, Color c, int ply) noexcept;

[[nodiscard]] SearchResult negaMax(Color c, int alpha, int beta, int depthLeft, int ply, bool canNull = true);

enum EFlag
{
	quiet_move,
	double_pawn_push,
	king_side_castle,
	queen_side_castle,
	capture,
	en_passant_capture,
	knight_promotion,
	bishop_promotion,
	rook_promotion,
	queen_promotion,
	knight_promo_capture,
	bishop_promo_capture,
	rook_promo_capture,
	queen_promo_capture
};

bool whiteKingSideCastlingRights{ true };
bool whiteQueenSideCastlingRights{ true };

bool blackKingSideCastlingRights{ true };
bool blackQueenSideCastlingRights{ true };

// Enumerate board squares
enum EnumSquare
{
	a8, b8, c8, d8, e8, f8, g8, h8,
	a7, b7, c7, d7, e7, f7, g7, h7,
	a6, b6, c6, d6, e6, f6, g6, h6,
	a5, b5, c5, d5, e5, f5, g5, h5,
	a4, b4, c4, d4, e4, f4, g4, h4,
	a3, b3, c3, d3, e3, f3, g3, h3,
	a2, b2, c2, d2, e2, f2, g2, h2,
	a1, b1, c1, d1, e1, f1, g1, h1
};

constexpr U64 rank8 = 0xFFULL;
constexpr U64 rank1 = 0xFFULL << 56;
constexpr U64 fileA = 0x0101010101010101ULL;
constexpr U64 fileH = 0x8080808080808080ULL;

constexpr int getFile(int sq) noexcept
{
	return sq % 8 + 1;
}

constexpr int getRank(int sq) noexcept
{
	return 8 - (sq / 8);
}

constexpr int stringToSquare(std::string_view str)
{
	if (str.length() != 2) return -1; // Invalid input

	char file = str[0];
	char rank = str[1];

	if (file < 'a' || file > 'h') return -1;
	if (rank < '1' || rank > '8') return -1;

	int fileNum = file - 'a'; // 0-7
	int rankNum = '8' - rank; // 0-7 

	return rankNum * 8 + fileNum; // Convert to 0-63
}

constexpr std::string squareToString(int square)
{
	char file = 'a' + (square % 8);
	char rank = '8' - (square / 8);
	return std::string(1, file) + std::string(1, rank);
}

enum Bitboard_index
{
	bb_empty = -1,
	bb_wpawn = 0,
	bb_bpawn,
	bb_wknight,
	bb_bknight,
	bb_wbishop,
	bb_bbishop,
	bb_wrook,
	bb_brook,
	bb_wqueen,
	bb_bqueen,
	bb_wking,
	bb_bking
};

//std::string pieceToUnicode(int piece)
//{ // Best solution
//	switch (piece)
//	{
//	case bb_wpawn:   return "♙";
//	case bb_wrook:   return "♖";
//	case bb_wknight: return "♘";
//	case bb_wbishop: return "♗";
//	case bb_wqueen:  return "♕";
//	case bb_wking:   return "♔";
//
//	case bb_bpawn:   return "♟";
//	case bb_brook:   return "♜";
//	case bb_bknight: return "♞";
//	case bb_bbishop: return "♝";
//	case bb_bqueen:  return "♛";
//	case bb_bking:   return "♚";
//
//	case bb_empty:   return ".";
//	}
//	return "?"; // fallback
//}

constexpr char pieceToChar(int piece) noexcept
{ // Temporary
	switch (piece)
	{
	case bb_wpawn:   return 'P';
	case bb_wrook:   return 'R';
	case bb_wknight: return 'N';
	case bb_wbishop: return 'B';
	case bb_wqueen:  return 'Q';
	case bb_wking:   return 'K';
	case bb_bpawn:   return 'p';
	case bb_brook:   return 'r';
	case bb_bknight: return 'n';
	case bb_bbishop: return 'b';
	case bb_bqueen:  return 'q';
	case bb_bking:   return 'k';
	default:          return '.';
	}
}


// Create Board Array / Main Board, holds Bitboard_index values
int mainBoard[64];

// Create the 12 bitboards for every piece
std::array<U64, 12> bitboardPieces;

// Attack tables
consteval std::array<U64, 64> makeKnightAttackTable()
{
	std::array<U64, 64> table{};
	for (int square = 0; square < 64; square++)
	{
		for (int target = 0; target < 64; target++)
		{
			int files = getFile(target) - getFile(square);
			int ranks = getRank(target) - getRank(square);
			if (files * files + ranks * ranks == 5) set_bit(table[square], target);
		}
	}
	return table;
}

consteval std::array<U64, 64> makeKingAttackTable()
{
	std::array<U64, 64> table{};
	for (int square = 0; square < 64; square++)
	{
		for (int target = 0; target < 64; target++)
		{
			int files = getFile(target) - getFile(square);
			int ranks = getRank(target) - getRank(square);
			if (files * files + ranks * ranks == 1 || files * files + ranks * ranks == 2)
				set_bit(table[square], target);
		}
	}
	return table;
}

consteval std::array<U64, 64> makeWhitePawnAttackTable()
{
	std::array<U64, 64> table{};
	for (int square = 0; square < 64; square++)
	{
		for (int target = 0; target < 64; target++)
		{
			int files = getFile(target) - getFile(square);
			int ranks = getRank(target) - getRank(square);
			if (files * files == 1 && ranks == 1) set_bit(table[square], target);
		}
	}
	return table;
}

consteval std::array<U64, 64> makeBlackPawnAttackTable()
{
	std::array<U64, 64> table{};
	for (int square = 0; square < 64; square++)
	{
		for (int target = 0; target < 64; target++)
		{
			int files = getFile(target) - getFile(square);
			int ranks = getRank(target) - getRank(square);
			if (files * files == 1 && ranks == -1) set_bit(table[square], target);
		}
	}
	return table;
}

constexpr std::array<U64, 64> knightAttackTable = makeKnightAttackTable();
constexpr std::array<U64, 64> whitePawnAttackTable = makeWhitePawnAttackTable();
constexpr std::array<U64, 64> blackPawnAttackTable = makeBlackPawnAttackTable();
constexpr std::array<U64, 64> kingAttackTable = makeKingAttackTable();

std::array<int, MAX_DEPTH> whichWhitePieceIndexWasThere;
std::array<int, MAX_DEPTH> whichBlackPieceIndexWasThere;

// Occupancy bitboards (white, black and all pieces)
U64 whitePiecesOccupancy;
U64 blackPiecesOccupancy;
U64 allPiecesOccupancy;

int getPieceIndex(int sq) noexcept
{
	return mainBoard[sq];
}

// Initialization of the piece bitboards
void initializeAllBoards() noexcept
{
	for (int i = bb_wpawn; i <= bb_bking; i++)
	{
		bitboardPieces[i] = 0ULL;
	}
	whitePiecesOccupancy = 0ULL;
	blackPiecesOccupancy = 0ULL;
	allPiecesOccupancy = 0ULL;

	for (int square = a8; square <= h1; square++)
	{
		if (square == a8 || square == h8)
		{
			set_bit(bitboardPieces[bb_brook], square);
			mainBoard[square] = bb_brook;
		}
		else if (square == b8 || square == g8)
		{
			set_bit(bitboardPieces[bb_bknight], square);
			mainBoard[square] = bb_bknight;
		}
		else if (square == c8 || square == f8)
		{
			set_bit(bitboardPieces[bb_bbishop], square);
			mainBoard[square] = bb_bbishop;
		}
		else if (square == d8)
		{
			set_bit(bitboardPieces[bb_bqueen], square);
			mainBoard[square] = bb_bqueen;
		}
		else if (square == e8)
		{
			set_bit(bitboardPieces[bb_bking], square);
			mainBoard[square] = bb_bking;
		}
		else if (square == a7 || square == b7 || square == c7 || square == d7 || square == e7
			|| square == f7 || square == g7 || square == h7)
		{
			set_bit(bitboardPieces[bb_bpawn], square);
			mainBoard[square] = bb_bpawn;
		}
		else if (square == a1 || square == h1)
		{
			set_bit(bitboardPieces[bb_wrook], square);
			mainBoard[square] = bb_wrook;
		}
		else if (square == b1 || square == g1)
		{
			set_bit(bitboardPieces[bb_wknight], square);
			mainBoard[square] = bb_wknight;
		}
		else if (square == c1 || square == f1)
		{
			set_bit(bitboardPieces[bb_wbishop], square);
			mainBoard[square] = bb_wbishop;
		}
		else if (square == d1)
		{
			set_bit(bitboardPieces[bb_wqueen], square);
			mainBoard[square] = bb_wqueen;
		}
		else if (square == e1)
		{
			set_bit(bitboardPieces[bb_wking], square);
			mainBoard[square] = bb_wking;
		}
		else if (square == a2 || square == b2 || square == c2 || square == d2 || square == e2
			|| square == f2 || square == g2 || square == h2)
		{
			set_bit(bitboardPieces[bb_wpawn], square);
			mainBoard[square] = bb_wpawn;
		}
		else
		{
			mainBoard[square] = bb_empty;
		}
	}

	// Occupancy bitboards initialization
	whitePiecesOccupancy = bitboardPieces[bb_wrook] | bitboardPieces[bb_wpawn] | bitboardPieces[bb_wknight] | bitboardPieces[bb_wbishop] | bitboardPieces[bb_wqueen] | bitboardPieces[bb_wking];
	blackPiecesOccupancy = bitboardPieces[bb_brook] | bitboardPieces[bb_bpawn] | bitboardPieces[bb_bknight] | bitboardPieces[bb_bbishop] | bitboardPieces[bb_bqueen] | bitboardPieces[bb_bking];
	allPiecesOccupancy = whitePiecesOccupancy | blackPiecesOccupancy;
}

/*
--------------------

TRANSPOSITION TABLES

--------------------
*/

U64 zobristPieces[12][64]; // every piece piece and square combo
U64 zobristSideToMove;
U64 zobristCastling[4];
U64 zobristEnPassant[8];
U64 positionKey; // current position hash, updated on make/unmake move

struct TTEntry
{
	U64 key; // position hash 
	int score; // evaluation score
	int depth; // depth reached
	Move bestMove; // best move found
	uint8_t flag; // type of score (exact, upper, lower)
};

constexpr int TT_SIZE = 1048576; // 2^20
std::vector<TTEntry> transpositionTable(TT_SIZE);

enum TTFlag
{
	TT_EXACT,
	TT_ALPHA,
	TT_BETA
};


void initializeZobrist()
{
	std::mt19937_64 rng(123456789);  // fixed seed = same numbers every run

	for (int piece = bb_wpawn; piece <= bb_bking; piece++)
	{
		for (int square = 0; square < 64; square++)
		{
			zobristPieces[piece][square] = rng();
		}
	}

	zobristSideToMove = rng();
	for (U64& key : zobristCastling) key = rng();
	for (U64& key : zobristEnPassant) key = rng();
}

U64 castlingKey() noexcept
{
	U64 key = 0ULL;
	if (whiteKingSideCastlingRights) key ^= zobristCastling[0];
	if (whiteQueenSideCastlingRights) key ^= zobristCastling[1];
	if (blackKingSideCastlingRights) key ^= zobristCastling[2];
	if (blackQueenSideCastlingRights) key ^= zobristCastling[3];
	return key;
}

U64 computePositionKey() noexcept
{
	// Called in every board initialization
	U64 key = 0ULL;

	for (int index = bb_wpawn; index <= bb_bking; index++)
	{
		for (int square = 0; square < 64; square++)
		{
			if (get_bit(bitboardPieces[index], square))
			{
				key ^= zobristPieces[index][square];
			}
		}
	}

	if (currentSideToMove == black)
	{
		key ^= zobristSideToMove;
	}

	key ^= castlingKey();
	return key;
}
 
std::array<U64, 64> rookSquareMasks;
std::array<U64, 64> bishopSquareMasks;

std::array<U64, 64> rookMagicNumbers{};
std::array<U64, 64> bishopMagicNumbers{};

std::array <std::array<U64, 4096>, 64> rookMagicTables; // 2^12, rook has at most 12 masks for a square
std::array <std::array<U64, 512>, 64> bishopMagicTables; // 2^9

U64 getSlidingAttackTable(int sq, U64 allPieces, const std::array<int, 4>& directions) noexcept
{
	U64 attackBoard = 0ULL;

	for (int dir : directions)
	{
		int target = sq;
		int prev = sq;
		for (int i = 1; i < 8; i++)
		{
			target = sq + i * dir;

			if (target < 0 || target > 63) break;

			int files = getFile(target) - getFile(prev);
			if (files * files > 1) break;

			set_bit(attackBoard, target);

			if (get_bit(allPieces, target)) break;

			prev = target;
		}
	}
	return attackBoard;
}

U64 getRookAttackTable(int sq, U64 allPieces) noexcept
{
	U64 blockers = allPieces & rookSquareMasks[sq];
	blockers *= rookMagicNumbers[sq];
	blockers >>= 64 - std::popcount(rookSquareMasks[sq]);
	return rookMagicTables[sq][blockers];
}

U64 getBishopAttackTable(int sq, U64 allPieces) noexcept
{
	U64 blockers = allPieces & bishopSquareMasks[sq];
	blockers *= bishopMagicNumbers[sq];
	blockers >>= 64 - std::popcount(bishopSquareMasks[sq]);
	return bishopMagicTables[sq][blockers];
}

U64 findMagic(int sq, U64 mask, const std::array<int, 4>& directions)
{
	std::vector<U64> blockerArrangements;
	std::vector<U64> answers;
	U64 arrangement = 0ULL;

	do
	{
		blockerArrangements.emplace_back(arrangement);
		answers.emplace_back(getSlidingAttackTable(sq, arrangement, directions));

		arrangement = (arrangement - mask) & mask;
	} while (arrangement != 0);

	U64 magicNumber = 0ULL;
	std::vector<U64> tables(blockerArrangements.size());
	bool clash = true;
	while (clash)
	{
		clash = false;
		static std::mt19937_64 rng(123456789);
		// 8 bits set on average with 3 bits, better chances to find a number
		U64 n1 = rng() % ULLONG_MAX;
		U64 n2 = rng() % ULLONG_MAX;
		U64 n3 = rng() % ULLONG_MAX;
		magicNumber = n1 & n2 & n3;
		std::fill(tables.begin(), tables.end(), 0ULL);

		for (size_t i = 0; i < blockerArrangements.size(); i++)
		{
			U64 index = blockerArrangements[i] * magicNumber;
			index >>= 64 - std::popcount(mask);

			if (tables[index] == 0) tables[index] = answers[i];
			else if (tables[index] == answers[i]) continue;
			else
			{
				clash = true;
				break;
			}
		}
	}

	if (directions == straightDirections) std::copy(tables.begin(), tables.end(), rookMagicTables[sq].begin());
	else std::copy(tables.begin(), tables.end(), bishopMagicTables[sq].begin());

	return magicNumber;
}

void initializeSquareMasks()
{
	U64 empty = 0ULL;
	for (int sq = 0; sq < 64; sq++)
	{
		int rank = getRank(sq);
		int file = getFile(sq);

		rookSquareMasks[sq] = getSlidingAttackTable(sq, empty, straightDirections);
		bishopSquareMasks[sq] = getSlidingAttackTable(sq, empty, diagonalDirections);

		if (rank != 1)
		{
			rookSquareMasks[sq] &= ~rank1;
			bishopSquareMasks[sq] &= ~rank1;
		}
		if (rank != 8)
		{
			rookSquareMasks[sq] &= ~rank8;
			bishopSquareMasks[sq] &= ~rank8;
		}
		if (file != 1)
		{
			rookSquareMasks[sq] &= ~fileA;
			bishopSquareMasks[sq] &= ~fileA;
		}
		if (file != 8)
		{
			rookSquareMasks[sq] &= ~fileH;
			bishopSquareMasks[sq] &= ~fileH;
		}
	}

	for (int sq = 0; sq < 64; sq++)
	{
		rookMagicNumbers[sq] = findMagic(sq, rookSquareMasks[sq], straightDirections);
		bishopMagicNumbers[sq] = findMagic(sq, bishopSquareMasks[sq], diagonalDirections);
	}
}

bool isSquareAttacked(int square, Color byColor) noexcept
{
	// Pawn attacks
	U64 pawnAttacks = (byColor == white)
		? blackPawnAttackTable[square] & bitboardPieces[bb_wpawn]
		: whitePawnAttackTable[square] & bitboardPieces[bb_bpawn];
	if (pawnAttacks) return true;

	// Knight attacks
	if (knightAttackTable[square] & bitboardPieces[(byColor == white) ? bb_wknight : bb_bknight]) return true;

	// King attacks for checking if kings are adjacent
	if (kingAttackTable[square] & bitboardPieces[(byColor == white) ? bb_wking : bb_bking]) return true;

	U64 rookAttackTable = getRookAttackTable(square, allPiecesOccupancy);
	U64 bishopAttackTable = getBishopAttackTable(square, allPiecesOccupancy);

	// Bishop / Queen
	if (bishopAttackTable & (bitboardPieces[(byColor == white) ? bb_wbishop : bb_bbishop]
		| bitboardPieces[(byColor == white) ? bb_wqueen : bb_bqueen])) return true;

	// Rook / Queen
	if (rookAttackTable & (bitboardPieces[(byColor == white) ? bb_wrook : bb_brook]
		| bitboardPieces[(byColor == white) ? bb_wqueen : bb_bqueen])) return true;

	return false;
}

bool isKingInCheck(Color c) noexcept
{
	U64 king = bitboardPieces[(c == white) ? bb_wking : bb_bking];
	assert(king != 0 && "King not found");
	int kingSquare = std::countr_zero(king);
	return isSquareAttacked(kingSquare, (c == white) ? black : white);
}

// PIECE SQUARE TABLE VALUES TAKEN FROM:
// https://chessprogramming.org/PeSTO's_Evaluation_Function#source-code
/* values from Rofchade: http://www.talkchess.com/forum3/viewtopic.php?f=2&t=68311&start=19 */
int pestoFlip(int sq) noexcept
{
	return sq ^ 56;
}

constexpr int mg_pawn_table[64] = {
	  0,   0,   0,   0,   0,   0,  0,   0,
	 98, 134,  61,  95,  68, 126, 34, -11,
	 -6,   7,  26,  31,  65,  56, 25, -20,
	-14,  13,   6,  21,  23,  12, 17, -23,
	-27,  -2,  -5,  12,  17,   6, 10, -25,
	-26,  -4,  -4, -10,   3,   3, 33, -12,
	-35,  -1, -20, -23, -15,  24, 38, -22,
	  0,   0,   0,   0,   0,   0,  0,   0,
};

constexpr int eg_pawn_table[64] = {
	  0,   0,   0,   0,   0,   0,   0,   0,
	178, 173, 158, 134, 147, 132, 165, 187,
	 94, 100,  85,  67,  56,  53,  82,  84,
	 32,  24,  13,   5,  -2,   4,  17,  17,
	 13,   9,  -3,  -7,  -7,  -8,   3,  -1,
	  4,   7,  -6,   1,   0,  -5,  -1,  -8,
	 13,   8,   8,  10,  13,   0,   2,  -7,
	  0,   0,   0,   0,   0,   0,   0,   0,
};

constexpr int mg_knight_table[64] = {
	-167, -89, -34, -49,  61, -97, -15, -107,
	 -73, -41,  72,  36,  23,  62,   7,  -17,
	 -47,  60,  37,  65,  84, 129,  73,   44,
	  -9,  17,  19,  53,  37,  69,  18,   22,
	 -13,   4,  16,  13,  28,  19,  21,   -8,
	 -23,  -9,  12,  10,  19,  17,  25,  -16,
	 -29, -53, -12,  -3,  -1,  18, -14,  -19,
	-105, -21, -58, -33, -17, -28, -19,  -23,
};

constexpr int eg_knight_table[64] = {
	-58, -38, -13, -28, -31, -27, -63, -99,
	-25,  -8, -25,  -2,  -9, -25, -24, -52,
	-24, -20,  10,   9,  -1,  -9, -19, -41,
	-17,   3,  22,  22,  22,  11,   8, -18,
	-18,  -6,  16,  25,  16,  17,   4, -18,
	-23,  -3,  -1,  15,  10,  -3, -20, -22,
	-42, -20, -10,  -5,  -2, -20, -23, -44,
	-29, -51, -23, -15, -22, -18, -50, -64,
};

constexpr int mg_bishop_table[64] = {
	-29,   4, -82, -37, -25, -42,   7,  -8,
	-26,  16, -18, -13,  30,  59,  18, -47,
	-16,  37,  43,  40,  35,  50,  37,  -2,
	 -4,   5,  19,  50,  37,  37,   7,  -2,
	 -6,  13,  13,  26,  34,  12,  10,   4,
	  0,  15,  15,  15,  14,  27,  18,  10,
	  4,  15,  16,   0,   7,  21,  33,   1,
	-33,  -3, -14, -21, -13, -12, -39, -21,
};

constexpr int eg_bishop_table[64] = {
	-14, -21, -11,  -8, -7,  -9, -17, -24,
	 -8,  -4,   7, -12, -3, -13,  -4, -14,
	  2,  -8,   0,  -1, -2,   6,   0,   4,
	 -3,   9,  12,   9, 14,  10,   3,   2,
	 -6,   3,  13,  19,  7,  10,  -3,  -9,
	-12,  -3,   8,  10, 13,   3,  -7, -15,
	-14, -18,  -7,  -1,  4,  -9, -15, -27,
	-23,  -9, -23,  -5, -9, -16,  -5, -17,
};

constexpr int mg_rook_table[64] = {
	 32,  42,  32,  51, 63,  9,  31,  43,
	 27,  32,  58,  62, 80, 67,  26,  44,
	 -5,  19,  26,  36, 17, 45,  61,  16,
	-24, -11,   7,  26, 24, 35,  -8, -20,
	-36, -26, -12,  -1,  9, -7,   6, -23,
	-45, -25, -16, -17,  3,  0,  -5, -33,
	-44, -16, -20,  -9, -1, 11,  -6, -71,
	-19, -13,   1,  17, 16,  7, -37, -26,
};

constexpr int eg_rook_table[64] = {
	13, 10, 18, 15, 12,  12,   8,   5,
	11, 13, 13, 11, -3,   3,   8,   3,
	 7,  7,  7,  5,  4,  -3,  -5,  -3,
	 4,  3, 13,  1,  2,   1,  -1,   2,
	 3,  5,  8,  4, -5,  -6,  -8, -11,
	-4,  0, -5, -1, -7, -12,  -8, -16,
	-6, -6,  0,  2, -9,  -9, -11,  -3,
	-9,  2,  3, -1, -5, -13,   4, -20,
};

constexpr int mg_queen_table[64] = {
	-28,   0,  29,  12,  59,  44,  43,  45,
	-24, -39,  -5,   1, -16,  57,  28,  54,
	-13, -17,   7,   8,  29,  56,  47,  57,
	-27, -27, -16, -16,  -1,  17,  -2,   1,
	 -9, -26,  -9, -10,  -2,  -4,   3,  -3,
	-14,   2, -11,  -2,  -5,   2,  14,   5,
	-35,  -8,  11,   2,   8,  15,  -3,   1,
	 -1, -18,  -9,  10, -15, -25, -31, -50,
};

constexpr int eg_queen_table[64] = {
	 -9,  22,  22,  27,  27,  19,  10,  20,
	-17,  20,  32,  41,  58,  25,  30,   0,
	-20,   6,   9,  49,  47,  35,  19,   9,
	  3,  22,  24,  45,  57,  40,  57,  36,
	-18,  28,  19,  47,  31,  34,  39,  23,
	-16, -27,  15,   6,   9,  17,  10,   5,
	-22, -23, -30, -16, -16, -23, -36, -32,
	-33, -28, -22, -43,  -5, -32, -20, -41,
};

constexpr int mg_king_table[64] = {
	-65,  23,  16, -15, -56, -34,   2,  13,
	 29,  -1, -20,  -7,  -8,  -4, -38, -29,
	 -9,  24,   2, -16, -20,   6,  22, -22,
	-17, -20, -12, -27, -30, -25, -14, -36,
	-49,  -1, -27, -39, -46, -44, -33, -51,
	-14, -14, -22, -46, -44, -30, -15, -27,
	  1,   7,  -8, -64, -43, -16,   9,   8,
	-15,  36,  12, -54,   8, -28,  24,  14,
};

constexpr int eg_king_table[64] = {
	-74, -35, -18, -18, -11,  15,   4, -17,
	-12,  17,  14,  17,  17,  38,  23,  11,
	 10,  17,  23,  15,  20,  45,  44,  13,
	 -8,  22,  24,  27,  26,  33,  26,   3,
	-18,  -4,  21,  24,  27,  23,   9, -11,
	-19,  -3,  11,  21,  23,  16,   7,  -9,
	-27, -11,   4,  13,  14,   4,  -5, -17,
	-53, -34, -21, -11, -28, -14, -24, -43
};

const int* mg_pesto_table[6] =
{
	mg_pawn_table,
	mg_knight_table,
	mg_bishop_table,
	mg_rook_table,
	mg_queen_table,
	mg_king_table
};

const int* eg_pesto_table[6] =
{
	eg_pawn_table,
	eg_knight_table,
	eg_bishop_table,
	eg_rook_table,
	eg_queen_table,
	eg_king_table
};

int gamephaseInc[12] = { 0,0,1,1,1,1,2,2,4,4,0,0 };
int mg_table[12][64];
int eg_table[12][64];

constexpr int mg_value[6] = { 82, 337, 365, 477, 1025,  0 };
constexpr int eg_value[6] = { 94, 281, 297, 512,  936,  0 };

void init_tables() noexcept
{
	for (int pc = bb_wpawn; pc <= bb_bking; pc++)
	{
		for (int sq = 0; sq < 64; sq++)
		{
			mg_table[pc][sq] = mg_value[pc / 2] + mg_pesto_table[pc / 2][(pc % 2) == 0 ? sq : pestoFlip(sq)];
			eg_table[pc][sq] = eg_value[pc / 2] + eg_pesto_table[pc / 2][(pc % 2) == 0 ? sq : pestoFlip(sq)];
		}
	}
}

int calculateEvaluation() noexcept
{
	// Adds when white benefits/black loses, subtracts when white loses/black benefits
	int evaluation{ 0 };

	int mg[2]{};
	int eg[2]{};
	int gamePhase = 0;

	U64 pieces = allPiecesOccupancy;
	while (pieces)
	{
		int square = std::countr_zero(pieces);
		pieces &= pieces - 1;

		// From positioning & piece value

		int pc = mainBoard[square];
		mg[pc % 2] += mg_table[pc][square];
		eg[pc % 2] += eg_table[pc][square];
		gamePhase += gamephaseInc[pc];

		// White pawn
		if ((get_bit(bitboardPieces[bb_wpawn], square) == 1)
			&& (get_bit(bitboardPieces[bb_wpawn], square - oneRank) == 1)) evaluation -= 25; // Doubled

		// Black pawn
		else if ((get_bit(bitboardPieces[bb_bpawn], square) == 1)
			&& (get_bit(bitboardPieces[bb_bpawn], square - oneRank) == 1)) evaluation += 25; // Doubled	

		// White bishop/queen
		else if (get_bit(bitboardPieces[bb_wbishop], square) == 1 || get_bit(bitboardPieces[bb_wqueen], square) == 1)
		{
			std::array<int, 4> bishopOffsets = { 7, 9, -7 , -9 };
			for (int offset : bishopOffsets)
			{
				int squareToMove = square + offset;

				if (squareToMove < 0 || squareToMove > 63) continue;

				// Wrap around check
				int fromFile = getFile(square);
				int toFile = getFile(squareToMove);
				if (abs(toFile - fromFile) != 1) continue;

				int fromRank = getRank(square);
				int toRank = getRank(squareToMove);
				if (abs(toRank - fromRank) != 1) continue;

				if (get_bit(blackPiecesOccupancy, squareToMove) == 1) evaluation += 5; // Can capture
				else if (get_bit(whitePiecesOccupancy, squareToMove) == 0) evaluation += 2; // Empty
			}
		}
		// Black bishop/queen
		else if (get_bit(bitboardPieces[bb_bbishop], square) == 1 || get_bit(bitboardPieces[bb_bqueen], square) == 1)
		{
			std::array<int, 4> bishopOffsets = { 7, 9, -7 , -9 };
			for (int offset : bishopOffsets)
			{
				int squareToMove = square + offset;

				if (squareToMove < 0 || squareToMove > 63) continue;

				// Wrap around check
				int fromFile = getFile(square);
				int toFile = getFile(squareToMove);
				if (abs(toFile - fromFile) != 1) continue;

				int fromRank = getRank(square);
				int toRank = getRank(squareToMove);
				if (abs(toRank - fromRank) != 1) continue;

				if (get_bit(whitePiecesOccupancy, squareToMove) == 1) evaluation -= 5; // Can capture
				else if (get_bit(blackPiecesOccupancy, squareToMove) == 0) evaluation -= 2; // Empty
			}
		}
		// White rook/queen
		else if (get_bit(bitboardPieces[bb_wrook], square) == 1 || get_bit(bitboardPieces[bb_wqueen], square) == 1)
		{
			if (square == a1)
			{
				if (get_bit(whitePiecesOccupancy, b1) == 1) evaluation -= 5;
				if (get_bit(whitePiecesOccupancy, a2) == 1) evaluation -= 5;
			}
			else if (square == h1)
			{
				if (get_bit(whitePiecesOccupancy, g1) == 1) evaluation -= 5;
				if (get_bit(whitePiecesOccupancy, h2) == 1) evaluation -= 5;
			}

			// mobility bonus
			for (int i = 0; i <= 3; i++)
			{
				int squareToCheck = 0;
				if (i == 0)
				{
					squareToCheck = square - 1;
					if (squareToCheck < 0 || getRank(square) != getRank(squareToCheck)) continue;
				}
				else if (i == 1)
				{
					squareToCheck = square + 1;
					if (squareToCheck > 63 || getRank(square) != getRank(squareToCheck)) continue;
				}
				else if (i == 2) squareToCheck = square - oneRank;
				else if (i == 3) squareToCheck = square + oneRank;

				if (squareToCheck > 63 || squareToCheck < 0) continue;

				if (get_bit(blackPiecesOccupancy, squareToCheck) == 1) evaluation += 5; // Can capture
				else if (get_bit(whitePiecesOccupancy, squareToCheck) == 0) evaluation += 2; // Empty
			}
		}
		// Black rook/queen
		else if (get_bit(bitboardPieces[bb_brook], square) == 1 || get_bit(bitboardPieces[bb_bqueen], square) == 1)
		{
			if (square == a8)
			{
				if (get_bit(blackPiecesOccupancy, b8) == 1) evaluation += 5;
				if (get_bit(blackPiecesOccupancy, a7) == 1) evaluation += 5;
			}
			else if (square == h8)
			{
				if (get_bit(blackPiecesOccupancy, g8) == 1) evaluation += 5;
				if (get_bit(blackPiecesOccupancy, h7) == 1) evaluation += 5;
			}

			// mobility bonus
			for (int i = 0; i <= 3; i++)
			{
				int squareToCheck = 0;
				if (i == 0)
				{
					squareToCheck = square - 1;
					if (squareToCheck < 0 || getRank(square) != getRank(squareToCheck)) continue;
				}
				else if (i == 1)
				{
					squareToCheck = square + 1;
					if (squareToCheck > 63 || getRank(square) != getRank(squareToCheck)) continue;
				}
				else if (i == 2) squareToCheck = square - oneRank;
				else if (i == 3) squareToCheck = square + oneRank;

				if (squareToCheck > 63 || squareToCheck < 0) continue;

				if (get_bit(whitePiecesOccupancy, squareToCheck) == 1) evaluation -= 5; // can capture
				else if (get_bit(blackPiecesOccupancy, squareToCheck) == 0) evaluation -= 2; // empty
			}
		}

		// White king
		else if (get_bit(bitboardPieces[bb_wking], square) == 1)
		{
			if (getRank(square) == 1)
			{
				if (get_bit(bitboardPieces[bb_wpawn], square - oneRank) == 1) evaluation += 10;
				if (getFile(square) != 1)
					if (get_bit(bitboardPieces[bb_wpawn], square - oneRank - 1) == 1) evaluation += 5;
				if (getFile(square) != 8)
					if (get_bit(bitboardPieces[bb_wpawn], square - oneRank + 1) == 1) evaluation += 5;
			}
		}
		// Black king
		else if (get_bit(bitboardPieces[bb_bking], square) == 1)
		{
			if (getRank(square) == 8)
			{
				if (get_bit(bitboardPieces[bb_bpawn], square + oneRank) == 1) evaluation -= 10;
				if (getFile(square) != 1)
					if (get_bit(bitboardPieces[bb_bpawn], square + oneRank - 1) == 1) evaluation -= 5;
				if (getFile(square) != 8)
					if (get_bit(bitboardPieces[bb_bpawn], square + oneRank + 1) == 1) evaluation -= 5;
			}
		}
	}

	// Discourage early queen moves
	if (get_bit(bitboardPieces[bb_wqueen], d1) == 0)
	{
		if (get_bit(bitboardPieces[bb_wknight], b1) == 1) evaluation -= 5;
		if (get_bit(bitboardPieces[bb_wknight], g1) == 1) evaluation -= 5;

		if (get_bit(bitboardPieces[bb_wbishop], c1) == 1) evaluation -= 5;
		if (get_bit(bitboardPieces[bb_wbishop], f1) == 1) evaluation -= 5;
	}
	if (get_bit(bitboardPieces[bb_bqueen], d8) == 0)
	{
		if (get_bit(bitboardPieces[bb_bknight], b8) == 1) evaluation += 5;
		if (get_bit(bitboardPieces[bb_bknight], g8) == 1) evaluation += 5;

		if (get_bit(bitboardPieces[bb_bbishop], c8) == 1) evaluation += 5;
		if (get_bit(bitboardPieces[bb_bbishop], f8) == 1) evaluation += 5;
	}

	/* tapered eval */
	int mgScore = mg[white] - mg[black];
	int egScore = eg[white] - eg[black];
	int mgPhase = gamePhase;
	if (mgPhase > 24) mgPhase = 24; /* in case of early promotion */
	int egPhase = 24 - mgPhase;

	return evaluation + (mgScore * mgPhase + egScore * egPhase) / 24;
}

void printBitboard(U64 bitboard)
{
	std::cout << '\n';

	// Loop over ranks
	for (int rank = 0; rank < 8; rank++)
	{

		// Loop over files
		for (int file = 0; file < 8; file++)
		{

			// Create square index
			int square = rank * 8 + file;

			// Print rank info
			if (file == 0)
			{
				std::cout << 8 - rank << "   ";
			}

			// Print bit state (either 1 or 0)
			std::cout << (get_bit(bitboard, square)) << " ";
		}

		// New line every rank
		std::cout << '\n';
	}

	// Print file info
	std::cout << '\n' << "    A B C D E F G H" << '\n';
}

void printMainboard()
{
	std::cout << "\n";

	for (int index = a8; index <= h1; index++)
	{

		// Print rank info
		if (index % 8 == 0)
		{
			int rank = 8 - (index / 8);
			std::cout << rank << "  ";
		}

		// Print square
		std::cout << pieceToChar(mainBoard[index]) << " ";

		// New line every rank
		if (index % 8 == 7)
		{
			std::cout << "\n";
		}
	}

	// Print file letters
	std::cout << "\n   A B C D E F G H\n";
	std::cout << '\n';
}

// Encode a move (Flag | From | To)
constexpr Move encodeMove(int from, int to, int flag) noexcept
{
	return (flag << 12) | (from << 6) | to;
}

constexpr int getFrom(Move m) noexcept { return (m >> 6) & 0x3F; }
constexpr int getTo(Move m) noexcept { return m & 0x3F; }
constexpr int getFlag(Move m) noexcept { return (m >> 12) & 0xF; }

std::vector<Move> whiteMoveLog;
std::vector<Move> blackMoveLog;

// GENERATE ALL PSEUDO LEGAL MOVES (checks legality after)
void getPseudoLegalMoves(Color c, std::array<Move, MAX_MOVES>& moveStack, int& moveCount) noexcept
{
	moveCount = 0;

	U64 currBitboard; // temporary bitboard for checking

	// Return opposite color to check for captures
	U64 currOccupancy = (c == white) ? whitePiecesOccupancy : blackPiecesOccupancy;
	U64 oppOccupancy = (c == white) ? blackPiecesOccupancy : whitePiecesOccupancy;

	bool kingSideCastlingRights = (c == white) ? whiteKingSideCastlingRights : blackKingSideCastlingRights;
	bool queenSideCastlingRights = (c == white) ? whiteQueenSideCastlingRights : blackQueenSideCastlingRights;

	// Iterate through every square
	U64 myPieces = currOccupancy;
	while (myPieces)
	{
		int square = std::countr_zero(myPieces);
		myPieces &= myPieces - 1;

		// Pawn Moves
		if (c == white)
		{
			// White pawn moves
			if (get_bit(bitboardPieces[bb_wpawn], square) == 1)
			{

				// Push
				if (getRank(square) <= 6 && get_bit(allPiecesOccupancy, square - oneRank) == 0)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank, quiet_move);
						moveCount++;
					}
				}

				// Double push
				if (getRank(square) == 2 && get_bit(allPiecesOccupancy, square - oneRank) == 0
					&& get_bit(allPiecesOccupancy, square - oneRank * 2) == 0)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank * 2, double_pawn_push);
						moveCount++;
					}
				}

				// Pawn capture left
				if (getRank(square) <= 6 && getFile(square) > 1 && get_bit(oppOccupancy, square - oneRank - 1) == 1)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank - 1, capture);
						moveCount++;
					}
				}
				// Pawn capture right
				if (getFile(square) < 8 && getRank(square) <= 6 && get_bit(oppOccupancy, square - oneRank + 1) == 1)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank + 1, capture);
						moveCount++;
					}
				}

				// En passant capture
				int lastBlackMove = (blackMoveLog.size() != 0) ? blackMoveLog.back() : 0;
				int lastBlackFlag = getFlag(lastBlackMove);
				// Left
				if (lastBlackFlag == double_pawn_push && getFile(square) > 1 && getRank(square) == 5 && getTo(lastBlackMove) == square - 1)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank - 1, en_passant_capture);
						moveCount++;
					}
				}
				// Right
				if (lastBlackFlag == double_pawn_push && getFile(square) < 8 && getRank(square) == 5 && getTo(lastBlackMove) == square + 1)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank + 1, en_passant_capture);
						moveCount++;
					}
				}

				// Promotions (no capture)
				if (getRank(square) == 7 && get_bit(allPiecesOccupancy, square - oneRank) == 0)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank, knight_promotion);
						moveCount++;
					}

					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank, bishop_promotion);
						moveCount++;
					}

					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank, rook_promotion);
						moveCount++;
					}

					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank, queen_promotion);
						moveCount++;
					}
				}

				// Promotion capture left
				if (getFile(square) > 1 && getRank(square) == 7 && get_bit(oppOccupancy, square - oneRank - 1) == 1)
				{

					// Knight
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank - 1, knight_promo_capture);
						moveCount++;
					}

					// Bishop
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank - 1, bishop_promo_capture);
						moveCount++;
					}

					// Rook
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank - 1, rook_promo_capture);
						moveCount++;
					}

					// Queen
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank - 1, queen_promo_capture);
						moveCount++;
					}
				}
				// Promotion capture right
				if (getFile(square) < 8 && getRank(square) == 7 && get_bit(oppOccupancy, square - oneRank + 1) == 1)
				{

					// Knight
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank + 1, knight_promo_capture);
						moveCount++;
					}

					// Bishop
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank + 1, bishop_promo_capture);
						moveCount++;
					}

					// Rook
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank + 1, rook_promo_capture);
						moveCount++;
					}

					// Queen
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square - oneRank + 1, queen_promo_capture);
						moveCount++;
					}
				}
			}
		}
		else if (c == black)
		{
			// Black pawn moves
			if (get_bit(bitboardPieces[bb_bpawn], square) == 1)
			{
				// Push
				if (getRank(square) >= 3 && get_bit(allPiecesOccupancy, square + oneRank) == 0)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank, quiet_move);
						moveCount++;
					}
				}

				// Double push
				if (getRank(square) == 7 && get_bit(allPiecesOccupancy, square + oneRank) == 0
					&& get_bit(allPiecesOccupancy, square + oneRank * 2) == 0)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank * 2, double_pawn_push);
						moveCount++;
					}
				}

				// Pawn capture left
				if (getRank(square) >= 3 && getFile(square) > 1 && get_bit(oppOccupancy, square + oneRank - 1) == 1)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank - 1, capture);
						moveCount++;
					}
				}
				// Pawn capture right
				if (getRank(square) >= 3 && getFile(square) < 8 && get_bit(oppOccupancy, square + oneRank + 1) == 1)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank + 1, capture);
						moveCount++;
					}
				}

				// En passant capture
				int lastWhiteMove = (whiteMoveLog.size() != 0) ? whiteMoveLog.back() : 0;
				int lastWhiteFlag = getFlag(lastWhiteMove);
				// Left
				if (lastWhiteFlag == double_pawn_push && getFile(square) > 1 && getRank(square) == 4 && getTo(lastWhiteMove) == square - 1)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank - 1, en_passant_capture);
						moveCount++;
					}
				}
				// Right
				if (lastWhiteFlag == double_pawn_push && getFile(square) < 8 && getRank(square) == 4 && getTo(lastWhiteMove) == square + 1)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank + 1, en_passant_capture);
						moveCount++;
					}
				}

				// Promotions (no capture)
				if (getRank(square) == 2 && get_bit(allPiecesOccupancy, square + oneRank) == 0)
				{
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank, knight_promotion);
						moveCount++;
					}

					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank, bishop_promotion);
						moveCount++;
					}

					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank, rook_promotion);
						moveCount++;
					}

					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank, queen_promotion);
						moveCount++;
					}
				}

				// Promotion capture left
				if (getFile(square) > 1 && getRank(square) == 2 && get_bit(oppOccupancy, square + oneRank - 1) == 1)
				{

					// Knight
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank - 1, knight_promo_capture);
						moveCount++;
					}
					// Bishop
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank - 1, bishop_promo_capture);
						moveCount++;
					}
					// Rook
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank - 1, rook_promo_capture);
						moveCount++;
					}
					// Queen
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank - 1, queen_promo_capture);
						moveCount++;
					}
				}
				// Promotion capture right
				if (getFile(square) < 8 && getRank(square) == 2 && get_bit(oppOccupancy, square + oneRank + 1) == 1)
				{

					// Knight
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank + 1, knight_promo_capture);
						moveCount++;
					}
					// Bishop
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank + 1, bishop_promo_capture);
						moveCount++;
					}
					// Rook
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank + 1, rook_promo_capture);
						moveCount++;
					}
					// Queen
					if (moveCount < MAX_MOVES)
					{
						moveStack[moveCount] = encodeMove(square, square + oneRank + 1, queen_promo_capture);
						moveCount++;
					}
				}
			}
		}


		// Knight

		currBitboard = (c == white) ? bitboardPieces[bb_wknight] : bitboardPieces[bb_bknight];

		if (get_bit(currBitboard, square) == 1)
		{
			U64 targets = knightAttackTable[square] & ~currOccupancy;

			while (targets)
			{
				int to = std::countr_zero(targets);
				targets &= targets - 1;
				int flag = get_bit(oppOccupancy, to) ? capture : quiet_move;
				if (moveCount < MAX_MOVES) moveStack[moveCount++] = encodeMove(square, to, flag);
			}
		}

		// Bishop / Queen

		currBitboard = ((c == white) ? bitboardPieces[bb_wbishop] : bitboardPieces[bb_bbishop])
			| ((c == white) ? bitboardPieces[bb_wqueen] : bitboardPieces[bb_bqueen]);

		if (get_bit(currBitboard, square) == 1)
		{
			U64 targets = getBishopAttackTable(square, allPiecesOccupancy) & ~currOccupancy;

			while (targets)
			{
				int to = std::countr_zero(targets);
				targets &= targets - 1;
				int flag = get_bit(oppOccupancy, to) ? capture : quiet_move;
				if (moveCount < MAX_MOVES) moveStack[moveCount++] = encodeMove(square, to, flag);
			}
		}

		// Rook / Queen

		currBitboard = ((c == white) ? bitboardPieces[bb_wrook] : bitboardPieces[bb_brook])
			| ((c == white) ? bitboardPieces[bb_wqueen] : bitboardPieces[bb_bqueen]);

		if (get_bit(currBitboard, square) == 1)
		{
			U64 targets = getRookAttackTable(square, allPiecesOccupancy) & ~currOccupancy;

			while (targets)
			{
				int to = std::countr_zero(targets);
				targets &= targets - 1;
				int flag = get_bit(oppOccupancy, to) ? capture : quiet_move;
				if (moveCount < MAX_MOVES) moveStack[moveCount++] = encodeMove(square, to, flag);
			}
		}

		// King

		currBitboard = (c == white) ? bitboardPieces[bb_wking] : bitboardPieces[bb_bking];

		if (get_bit(currBitboard, square) == 1)
		{
			U64 targets = kingAttackTable[square] & ~currOccupancy;

			while (targets)
			{
				int to = std::countr_zero(targets);
				targets &= targets - 1;
				int flag = get_bit(oppOccupancy, to) ? capture : quiet_move;
				if (moveCount < MAX_MOVES) moveStack[moveCount++] = encodeMove(square, to, flag);
			}

			int kingSquare = (c == white) ? e1 : e8;

			if (kingSideCastlingRights && get_bit(currBitboard, kingSquare) == 1 && get_bit(bitboardPieces[(c == white) ? bb_wrook : bb_brook], (c == white) ? h1 : h8) == 1
				&& get_bit(allPiecesOccupancy, square + 1) == 0 && get_bit(allPiecesOccupancy, square + 2) == 0)
			{
				// King side castling
				if (moveCount < MAX_MOVES)
				{
					// Ensure no castling through checks
					Color opponent = (c == white) ? black : white;
					if (!isSquareAttacked(square, opponent) && !isSquareAttacked(square + 1, opponent) && !isSquareAttacked(square + 2, opponent))
					{
						moveStack[moveCount++] = encodeMove(square, square + 2, king_side_castle);
					}
				}
			}

			if (queenSideCastlingRights && get_bit(currBitboard, kingSquare) == 1 && get_bit(bitboardPieces[((c == white) ? bb_wrook : bb_brook)], ((c == white) ? a1 : a8)) == 1
				&& get_bit(allPiecesOccupancy, square - 1) == 0 && get_bit(allPiecesOccupancy, square - 2) == 0 && get_bit(allPiecesOccupancy, square - 3) == 0)
			{
				// Queen side castling
				if (moveCount < MAX_MOVES)
				{
					// Ensure no castling through checks
					Color opponent = (c == white) ? black : white;
					if (!isSquareAttacked(square, opponent) && !isSquareAttacked(square - 1, opponent) && !isSquareAttacked(square - 2, opponent))
					{
						moveStack[moveCount++] = encodeMove(square, square - 2, queen_side_castle);
					}
				}
			}
		}
	}

	moveCount = std::min(moveCount, MAX_MOVES);
}

std::array<bool, MAX_DEPTH> savedWKS, savedWQS, savedBKS, savedBQS;
std::array<U64, MAX_DEPTH> savedKey;
std::vector<U64> keyHistory;

void makeMove(Move m, Color c, int ply)
{
	savedKey[ply] = positionKey;
	keyHistory.push_back(positionKey);
	savedWKS[ply] = whiteKingSideCastlingRights;
	savedWQS[ply] = whiteQueenSideCastlingRights;
	savedBKS[ply] = blackKingSideCastlingRights;
	savedBQS[ply] = blackQueenSideCastlingRights;

	positionKey ^= castlingKey();
	std::vector<Move>& oppMoveLog = (c == white) ? blackMoveLog : whiteMoveLog;
	if (!oppMoveLog.empty() && getFlag(oppMoveLog.back()) == double_pawn_push)
	{
		positionKey ^= zobristEnPassant[getTo(oppMoveLog.back()) % 8];
	}

	int from = getFrom(m);
	int to = getTo(m);
	int flag = getFlag(m);

	int currPieceIndex = getPieceIndex(from);

	int pawnbbIndex = (c == white) ? bb_wpawn : bb_bpawn;

	int& whichOppPieceIndex = (c == white) ? whichBlackPieceIndexWasThere[ply] : whichWhitePieceIndexWasThere[ply];

	Color cOpp = (c == white) ? black : white;

	U64& currOccupancy = (c == white) ? whitePiecesOccupancy : blackPiecesOccupancy;
	U64& oppOccupancy = (c == white) ? blackPiecesOccupancy : whitePiecesOccupancy;

	bool& kingSideCastlingRights = (c == white) ? whiteKingSideCastlingRights : blackKingSideCastlingRights;
	bool& queenSideCastlingRights = (c == white) ? whiteQueenSideCastlingRights : blackQueenSideCastlingRights;

	if (flag == capture || flag >= knight_promo_capture)
	{
		whichOppPieceIndex = getPieceIndex(to); // No need to check for ep, a pawn was always there
	}

	// Quiet move / pawn double push
	if (flag == quiet_move || flag == double_pawn_push)
	{
		pop_bit(bitboardPieces[currPieceIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		mainBoard[from] = bb_empty;

		set_bit(bitboardPieces[currPieceIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = currPieceIndex;

		positionKey ^= zobristPieces[currPieceIndex][from];
		positionKey ^= zobristPieces[currPieceIndex][to];

	}

	// Capture
	else if (flag == capture)
	{
		pop_bit(bitboardPieces[currPieceIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		mainBoard[from] = bb_empty;

		pop_bit(bitboardPieces[getPieceIndex(to)], to);
		pop_bit(oppOccupancy, to);

		set_bit(bitboardPieces[currPieceIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = currPieceIndex;

		positionKey ^= zobristPieces[currPieceIndex][from];
		positionKey ^= zobristPieces[whichOppPieceIndex][to];
		positionKey ^= zobristPieces[currPieceIndex][to];
	}

	// Promotion (no capture)
	else if (flag >= knight_promotion && flag <= queen_promotion)
	{
		int promoIndex{ 0 };
		if (flag == knight_promotion)
		{
			promoIndex = (c == white) ? bb_wknight : bb_bknight;
		}
		else if (flag == bishop_promotion)
		{
			promoIndex = (c == white) ? bb_wbishop : bb_bbishop;
		}
		else if (flag == rook_promotion)
		{
			promoIndex = (c == white) ? bb_wrook : bb_brook;
		}
		else if (flag == queen_promotion)
		{
			promoIndex = (c == white) ? bb_wqueen : bb_bqueen;
		}

		pop_bit(bitboardPieces[pawnbbIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		mainBoard[from] = bb_empty;

		set_bit(bitboardPieces[promoIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = promoIndex;

		positionKey ^= zobristPieces[pawnbbIndex][from];
		positionKey ^= zobristPieces[promoIndex][to];
	}

	// Promotion with capture
	else if (flag >= knight_promo_capture)
	{
		int promoIndex{ 0 };
		if (flag == knight_promo_capture)
		{
			promoIndex = (c == white) ? bb_wknight : bb_bknight;
		}
		else if (flag == bishop_promo_capture)
		{
			promoIndex = (c == white) ? bb_wbishop : bb_bbishop;
		}
		else if (flag == rook_promo_capture)
		{
			promoIndex = (c == white) ? bb_wrook : bb_brook;
		}
		else if (flag == queen_promo_capture)
		{
			promoIndex = (c == white) ? bb_wqueen : bb_bqueen;
		}

		pop_bit(bitboardPieces[pawnbbIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		mainBoard[from] = bb_empty;

		pop_bit(bitboardPieces[getPieceIndex(to)], to);
		pop_bit(oppOccupancy, to);

		set_bit(bitboardPieces[promoIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = promoIndex;

		positionKey ^= zobristPieces[pawnbbIndex][from];
		positionKey ^= zobristPieces[whichOppPieceIndex][to];
		positionKey ^= zobristPieces[promoIndex][to];
	}

	// En passant
	else if (flag == en_passant_capture)
	{
		//printMainboard();
		whichOppPieceIndex = (c == white) ? bb_bpawn : bb_wpawn; // Store captured pawn
		pop_bit(bitboardPieces[pawnbbIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		mainBoard[from] = bb_empty;

		pop_bit(bitboardPieces[(c == white) ? bb_bpawn : bb_wpawn], to + ((c == white) ? oneRank : -oneRank));
		pop_bit(oppOccupancy, to + ((c == white) ? oneRank : -oneRank));
		pop_bit(allPiecesOccupancy, to + ((c == white) ? oneRank : -oneRank));
		mainBoard[to + ((c == white) ? oneRank : -oneRank)] = bb_empty;

		set_bit(bitboardPieces[pawnbbIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = pawnbbIndex;
		//printMainboard();

		positionKey ^= zobristPieces[pawnbbIndex][from];
		positionKey ^= zobristPieces[(c == white) ? bb_bpawn : bb_wpawn][to + ((c == white) ? oneRank : -oneRank)];
		positionKey ^= zobristPieces[pawnbbIndex][to];
	}

	// King side castling
	else if (flag == king_side_castle && kingSideCastlingRights)
	{
		int kingIndex = (c == white) ? bb_wking : bb_bking;

		pop_bit(bitboardPieces[kingIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		pop_bit(bitboardPieces[(c == white) ? bb_wrook : bb_brook], from + 3);
		pop_bit(currOccupancy, from + 3);
		pop_bit(allPiecesOccupancy, from + 3);
		mainBoard[from] = bb_empty;
		mainBoard[from + 3] = bb_empty;

		set_bit(bitboardPieces[kingIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		set_bit(bitboardPieces[(c == white) ? bb_wrook : bb_brook], to - 1);
		set_bit(currOccupancy, to - 1);
		set_bit(allPiecesOccupancy, to - 1);
		mainBoard[to] = kingIndex;
		mainBoard[to - 1] = (c == white) ? bb_wrook : bb_brook;

		positionKey ^= zobristPieces[kingIndex][from];
		positionKey ^= zobristPieces[(c == white) ? bb_wrook : bb_brook][from + 3];

		positionKey ^= zobristPieces[kingIndex][to];
		positionKey ^= zobristPieces[(c == white) ? bb_wrook : bb_brook][to - 1];
	}

	// Queen side castling
	else if (flag == queen_side_castle && queenSideCastlingRights)
	{
		int kingIndex = (c == white) ? bb_wking : bb_bking;

		pop_bit(bitboardPieces[kingIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		pop_bit(bitboardPieces[(c == white) ? bb_wrook : bb_brook], from - 4);
		pop_bit(currOccupancy, from - 4);
		pop_bit(allPiecesOccupancy, from - 4);
		mainBoard[from] = bb_empty;
		mainBoard[from - 4] = bb_empty;

		set_bit(bitboardPieces[kingIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		set_bit(bitboardPieces[(c == white) ? bb_wrook : bb_brook], to + 1);
		set_bit(currOccupancy, to + 1);
		set_bit(allPiecesOccupancy, to + 1);
		mainBoard[to] = kingIndex;
		mainBoard[to + 1] = (c == white) ? bb_wrook : bb_brook;

		positionKey ^= zobristPieces[kingIndex][from];
		positionKey ^= zobristPieces[(c == white) ? bb_wrook : bb_brook][from - 4];

		positionKey ^= zobristPieces[kingIndex][to];
		positionKey ^= zobristPieces[(c == white) ? bb_wrook : bb_brook][to + 1];
	}

	((c == white) ? whiteMoveLog : blackMoveLog).push_back(m);

	if (from == e1 || to == e1) { whiteKingSideCastlingRights = false; whiteQueenSideCastlingRights = false; }
	if (from == e8 || to == e8) { blackKingSideCastlingRights = false; blackQueenSideCastlingRights = false; }
	if (from == a1 || to == a1) whiteQueenSideCastlingRights = false;
	if (from == h1 || to == h1) whiteKingSideCastlingRights = false;
	if (from == a8 || to == a8) blackQueenSideCastlingRights = false;
	if (from == h8 || to == h8) blackKingSideCastlingRights = false;

	positionKey ^= castlingKey();
	if (flag == double_pawn_push) positionKey ^= zobristEnPassant[to % 8];
	positionKey ^= zobristSideToMove;
}

void unmakeMove(Move m, Color c, int ply) noexcept
{
	int from = getTo(m);
	int to = getFrom(m);
	int flag = getFlag(m);

	int currPieceIndex = getPieceIndex(from);

	int pawnbbIndex = (c == white) ? bb_wpawn : bb_bpawn;

	int whichOppPieceIndex = (c == white) ? whichBlackPieceIndexWasThere[ply] : whichWhitePieceIndexWasThere[ply];

	Color cOpp = (c == white) ? black : white;

	U64& currOccupancy = (c == white) ? whitePiecesOccupancy : blackPiecesOccupancy;
	U64& oppOccupancy = (c == white) ? blackPiecesOccupancy : whitePiecesOccupancy;

	bool& kingSideCastlingRights = (c == white) ? whiteKingSideCastlingRights : blackKingSideCastlingRights;
	bool& queenSideCastlingRights = (c == white) ? whiteQueenSideCastlingRights : blackQueenSideCastlingRights;

	// Quiet move / double pawn push
	if (flag == quiet_move || flag == double_pawn_push)
	{
		pop_bit(bitboardPieces[currPieceIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		mainBoard[from] = bb_empty;

		set_bit(bitboardPieces[currPieceIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = currPieceIndex;

		positionKey ^= zobristPieces[currPieceIndex][from];
		positionKey ^= zobristPieces[currPieceIndex][to];
	}

	// Capture
	else if (flag == capture)
	{
		pop_bit(bitboardPieces[currPieceIndex], from);
		pop_bit(currOccupancy, from);
		mainBoard[from] = whichOppPieceIndex;

		set_bit(bitboardPieces[whichOppPieceIndex], from);
		set_bit(oppOccupancy, from);

		set_bit(bitboardPieces[currPieceIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = currPieceIndex;

		positionKey ^= zobristPieces[currPieceIndex][from];
		positionKey ^= zobristPieces[whichOppPieceIndex][from];
		positionKey ^= zobristPieces[currPieceIndex][to];
	}

	// Promotion without capture
	else if (flag >= knight_promotion && flag <= queen_promotion)
	{
		int promoIndex{ 0 };
		if (flag == knight_promotion)
		{
			promoIndex = (c == white) ? bb_wknight : bb_bknight;
		}
		else if (flag == bishop_promotion)
		{
			promoIndex = (c == white) ? bb_wbishop : bb_bbishop;
		}
		else if (flag == rook_promotion)
		{
			promoIndex = (c == white) ? bb_wrook : bb_brook;
		}
		else if (flag == queen_promotion)
		{
			promoIndex = (c == white) ? bb_wqueen : bb_bqueen;
		}

		pop_bit(bitboardPieces[promoIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		mainBoard[from] = bb_empty;

		set_bit(bitboardPieces[pawnbbIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = pawnbbIndex;

		positionKey ^= zobristPieces[promoIndex][from];
		positionKey ^= zobristPieces[pawnbbIndex][to];
	}

	// Promotion with capture
	else if (flag >= knight_promo_capture && flag <= queen_promo_capture)
	{
		int promoIndex{ 0 };
		if (flag == knight_promo_capture)
		{
			promoIndex = (c == white) ? bb_wknight : bb_bknight;
		}
		else if (flag == bishop_promo_capture)
		{
			promoIndex = (c == white) ? bb_wbishop : bb_bbishop;
		}
		else if (flag == rook_promo_capture)
		{
			promoIndex = (c == white) ? bb_wrook : bb_brook;
		}
		else if (flag == queen_promo_capture)
		{
			promoIndex = (c == white) ? bb_wqueen : bb_bqueen;
		}

		pop_bit(bitboardPieces[promoIndex], from);
		pop_bit(currOccupancy, from);
		mainBoard[from] = whichOppPieceIndex;

		set_bit(bitboardPieces[whichOppPieceIndex], from);
		set_bit(oppOccupancy, from);

		set_bit(bitboardPieces[pawnbbIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = pawnbbIndex;

		positionKey ^= zobristPieces[promoIndex][from];
		positionKey ^= zobristPieces[whichOppPieceIndex][from];
		positionKey ^= zobristPieces[pawnbbIndex][to];
	}

	// En passant
	else if (flag == en_passant_capture)
	{
		//printMainboard();
		pop_bit(bitboardPieces[pawnbbIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		mainBoard[from] = bb_empty;

		int capturedPawnSquare = getTo(m) + ((c == white) ? oneRank : -oneRank);

		set_bit(bitboardPieces[(c == white) ? bb_bpawn : bb_wpawn], capturedPawnSquare);
		set_bit(oppOccupancy, capturedPawnSquare);
		set_bit(allPiecesOccupancy, capturedPawnSquare);
		mainBoard[capturedPawnSquare] = (c == white) ? bb_bpawn : bb_wpawn;

		set_bit(bitboardPieces[pawnbbIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		mainBoard[to] = pawnbbIndex;
		//printMainboard();

		positionKey ^= zobristPieces[pawnbbIndex][from];
		positionKey ^= zobristPieces[(c == white) ? bb_bpawn : bb_wpawn][capturedPawnSquare];
		positionKey ^= zobristPieces[pawnbbIndex][to];
	}

	// King side castling
	else if (flag == king_side_castle)
	{
		int kingIndex = (c == white) ? bb_wking : bb_bking;

		pop_bit(bitboardPieces[kingIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		pop_bit(bitboardPieces[(c == white) ? bb_wrook : bb_brook], from - 1);
		pop_bit(currOccupancy, from - 1);
		pop_bit(allPiecesOccupancy, from - 1);
		mainBoard[from] = bb_empty;
		mainBoard[from - 1] = bb_empty;

		set_bit(bitboardPieces[kingIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		set_bit(bitboardPieces[(c == white) ? bb_wrook : bb_brook], to + 3);
		set_bit(currOccupancy, to + 3);
		set_bit(allPiecesOccupancy, to + 3);
		mainBoard[to] = kingIndex;
		mainBoard[to + 3] = (c == white) ? bb_wrook : bb_brook;

		positionKey ^= zobristPieces[kingIndex][from];
		positionKey ^= zobristPieces[(c == white) ? bb_wrook : bb_brook][from - 1];

		positionKey ^= zobristPieces[kingIndex][to];
		positionKey ^= zobristPieces[(c == white) ? bb_wrook : bb_brook][to + 3];
	}

	// Queen side castling
	else if (flag == queen_side_castle)
	{
		int kingIndex = (c == white) ? bb_wking : bb_bking;

		pop_bit(bitboardPieces[kingIndex], from);
		pop_bit(currOccupancy, from);
		pop_bit(allPiecesOccupancy, from);
		pop_bit(bitboardPieces[(c == white) ? bb_wrook : bb_brook], from + 1);
		pop_bit(currOccupancy, from + 1);
		pop_bit(allPiecesOccupancy, from + 1);
		mainBoard[from] = bb_empty;
		mainBoard[from + 1] = bb_empty;

		set_bit(bitboardPieces[kingIndex], to);
		set_bit(currOccupancy, to);
		set_bit(allPiecesOccupancy, to);
		set_bit(bitboardPieces[(c == white) ? bb_wrook : bb_brook], to - 4);
		set_bit(currOccupancy, to - 4);
		set_bit(allPiecesOccupancy, to - 4);
		mainBoard[to] = kingIndex;
		mainBoard[to - 4] = (c == white) ? bb_wrook : bb_brook;

		positionKey ^= zobristPieces[kingIndex][from];
		positionKey ^= zobristPieces[(c == white) ? bb_wrook : bb_brook][from + 1];

		positionKey ^= zobristPieces[kingIndex][to];
		positionKey ^= zobristPieces[(c == white) ? bb_wrook : bb_brook][to - 4];
	}

	((c == white) ? whiteMoveLog : blackMoveLog).pop_back();

	whiteKingSideCastlingRights = savedWKS[ply];
	whiteQueenSideCastlingRights = savedWQS[ply];
	blackKingSideCastlingRights = savedBKS[ply];
	blackQueenSideCastlingRights = savedBQS[ply];

	positionKey = savedKey[ply];
	keyHistory.pop_back();
}

constexpr std::array<int, 12> pieceValueMVV = { 100, 100, 300, 300, 300, 300, 500, 500, 900, 900, 10000, 10000 };

int scoreMove(Color c, Move m, int ply) noexcept
{
	int from = getFrom(m);
	int to = getTo(m);
	int flag = getFlag(m);

	if (flag == capture || flag >= knight_promo_capture)
	{
		int attackerValue = pieceValueMVV[getPieceIndex(from)];
		int victimValue = pieceValueMVV[getPieceIndex(to)];

		return victimValue * 10 - attackerValue;
	}
	else if (flag == knight_promotion)
	{
		return 3000;
	}
	else if (flag == bishop_promotion)
	{
		return 3000;
	}
	else if (flag == rook_promotion)
	{
		return 5000;
	}
	else if (flag == queen_promotion)
	{
		return 9000;
	}
	else if (flag == king_side_castle)
	{
		return 2000;
	}
	else if (flag == queen_side_castle)
	{
		return 1500;
	}

	if (m == killerMoves[ply][0] || m == killerMoves[ply][1])
	{
		return 800;
	}

	return 0;
}

void sortMoves(Color c, std::array<Move, MAX_MOVES>& moves, int moveCount, int ply) noexcept
{
	if (moveCount >= MAX_MOVES) return;

	std::array<int, MAX_MOVES> scores;
	for (int i = 0; i < moveCount; i++)
	{
		scores[i] = scoreMove(c, moves[i], ply);
	}

	for (int i = 1; i < moveCount; i++)
	{
		Move key = moves[i];
		int keyScore = scores[i];
		int j = i - 1;

		while (j >= 0 && scores[j] < keyScore)
		{
			moves[j + 1] = moves[j];
			scores[j + 1] = scores[j];
			j--;
		}

		moves[j + 1] = key;
		scores[j + 1] = keyScore;
	}
}

std::unordered_map<U64, std::vector<Move>> openingBook;

void loadOpeningBook()
{
	for (std::string_view line : openingLines)
	{
		initializeAllBoards();
		currentSideToMove = white;
		whiteMoveLog.clear();
		blackMoveLog.clear();
		keyHistory.clear();
		whiteKingSideCastlingRights = true;
		whiteQueenSideCastlingRights = true;
		blackKingSideCastlingRights = true;
		blackQueenSideCastlingRights = true;
		plyCounter = 0;
		positionKey = computePositionKey();

		for (size_t i = 0; i < line.size(); i += 5)
		{
			std::string_view moveStr = line.substr(i, 4);

			// Parse move
			int from = stringToSquare(moveStr.substr(0, 2));
			int to = stringToSquare(moveStr.substr(2, 2));

			// Generate moves and find the matching one
			std::array<Move, MAX_MOVES> moveList;
			int moveCount;
			getPseudoLegalMoves(currentSideToMove, moveList, moveCount);

			for (int j = 0; j < moveCount; j++)
			{
				if (getFrom(moveList[j]) == from && getTo(moveList[j]) == to)
				{
					std::vector<Move>& moves = openingBook[positionKey];
					if (std::find(moves.begin(), moves.end(), moveList[j]) == moves.end())
					{
						moves.push_back(moveList[j]);
					}
					makeMove(moveList[j], currentSideToMove, plyCounter);
					currentSideToMove = (currentSideToMove == white) ? black : white;
					break;
				}
			}
		}
	}

	initializeAllBoards();
	currentSideToMove = white;
	whiteMoveLog.clear();
	blackMoveLog.clear();
	keyHistory.clear();
	whiteKingSideCastlingRights = true;
	whiteQueenSideCastlingRights = true;
	blackKingSideCastlingRights = true;
	blackQueenSideCastlingRights = true;
	plyCounter = 0;
	positionKey = computePositionKey();
}

// Search Algorithms

int quiescence(Color c, int alpha, int beta, int ply)
{
	if ((++nodes & checkInterval) == 0 && std::chrono::steady_clock::now() >= deadline)
		stopSearch = true;
	if (stopSearch) return 0;

	if (ply >= MAX_DEPTH - 1)
	{
		int eval = calculateEvaluation();
		return (c == white) ? eval : -eval;
	}

	int static_eval = calculateEvaluation();
	if (c == black) static_eval = -static_eval;

	// Stand Pat
	int best_value = static_eval;
	if (best_value >= beta) return best_value;
	if (best_value + 1000 < alpha) return alpha; // Skip hopeless captures
	if (best_value > alpha) alpha = best_value;

	std::array<Move, MAX_MOVES> moves;
	int moveCount = 0;
	getPseudoLegalMoves(c, moves, moveCount);
	sortMoves(c, moves, moveCount, ply);

	for (int i = 0; i < moveCount; i++)
	{
		int flag = getFlag(moves[i]);
		if (flag != capture && flag != en_passant_capture && flag < knight_promo_capture) continue;
		// ignore non captures

		makeMove(moves[i], c, ply);

		if (!isKingInCheck(c))
		{
			int score = -quiescence((c == white) ? black : white, -beta, -alpha, ply + 1);

			unmakeMove(moves[i], c, ply);

			if (stopSearch) return 0;

			if (score >= beta) return score;
			if (score > best_value) best_value = score;
			if (score > alpha) alpha = score;
		}
		else unmakeMove(moves[i], c, ply);
	}

	return best_value;
}

void storeKiller(Move m, int ply) noexcept
{
	if (m != killerMoves[ply][0])
	{
		killerMoves[ply][1] = killerMoves[ply][0];
		killerMoves[ply][0] = m;
	}
}

[[nodiscard]] SearchResult negaMax(Color c, int alpha, int beta, int depthLeft, int ply, bool canNull)
{
	if ((++nodes & checkInterval) == 0 && std::chrono::steady_clock::now() >= deadline)
		stopSearch = true;
	if (stopSearch) return { 0, 0 };

	// Same position as earlier in the game or search, score it as a draw
	if (ply > 0)
	{
		for (int i = static_cast<int>(keyHistory.size()) - 2; i >= 0; i -= 2)
		{
			if (keyHistory[i] == positionKey) return { 0, 0 };
		}
	}

	Color opponent = (c == white) ? black : white;
	int originalAlpha = alpha;
	int index = positionKey % TT_SIZE;
	TTEntry* entry = &transpositionTable[index];
	int movesSearched = 0;

	// not at the root, so a stored move cant repeat without searching
	if (ply > 0 && entry->key == positionKey && entry->depth >= depthLeft)
	{
		if (entry->flag == TT_EXACT)
		{
			return { entry->bestMove, entry->score };
		}
		else if (entry->flag == TT_ALPHA && entry->score <= alpha)
		{
			//position is bad
			return { entry->bestMove, alpha };
		}
		else if (entry->flag == TT_BETA && entry->score >= beta)
		{
			//position is good (cutoff)
			return { entry->bestMove, beta };
		}
	}

	if (depthLeft == 0)
	{
		//int evaluation = calculateEvaluation();
		//return { 0, (c == white) ? evaluation : -evaluation; }
		return { 0, quiescence(c, alpha, beta, ply) };
	}

	bool wasInCheck = isKingInCheck(c);

	// Null move
	if (canNull && ply > 0 && depthLeft >= 3 && !wasInCheck &&
		(((c == white) ? whitePiecesOccupancy : blackPiecesOccupancy) ^
			bitboardPieces[(c == white) ? bb_wking : bb_bking] ^
			bitboardPieces[(c == white) ? bb_wpawn : bb_bpawn]))
	{
		std::vector<Move>& myLog = (c == white) ? whiteMoveLog : blackMoveLog;
		std::vector<Move>& oppLog = (c == white) ? blackMoveLog : whiteMoveLog;
		U64 keyBeforeNull = positionKey;

		keyHistory.push_back(positionKey);
		if (!oppLog.empty() && getFlag(oppLog.back()) == double_pawn_push)
		{
			positionKey ^= zobristEnPassant[getTo(oppLog.back()) % 8];
		}
		positionKey ^= zobristSideToMove;
		myLog.push_back(0);

		SearchResult result = negaMax(opponent, -beta, -beta + 1, depthLeft - 3, ply + 1, false);

		myLog.pop_back();
		keyHistory.pop_back();
		positionKey = keyBeforeNull;

		if (stopSearch) return { 0, 0 };
		if (-result.score >= beta) return { 0, beta };
	}

	int bestValue = minScore;
	Move bestMove = 0;
	bool hasLegalMoves{ false };

	getPseudoLegalMoves(c, moveStack[ply], moveCountStack[ply]); // get pseudo legal moves
	sortMoves(c, moveStack[ply], moveCountStack[ply], ply);

	// Search stored tt table move from invalid score
	Move ttMove = 0;
	if (entry->key == positionKey) ttMove = entry->bestMove;

	if (ttMove != 0)
	{
		makeMove(ttMove, c, ply);

		if (!isKingInCheck(c))
		{
			hasLegalMoves = true;
			++movesSearched;
			SearchResult result = negaMax(opponent, -beta, -alpha, depthLeft - 1, ply + 1);
			if (stopSearch)
			{
				unmakeMove(ttMove, c, ply);
				return { 0, 0 };
			}
			int score = -result.score;

			if (score > bestValue)
			{
				bestValue = score;
				bestMove = ttMove;
				if (score > alpha)
				{
					alpha = score;
				}
			}
			if (score >= beta)
			{
				int flag = getFlag(ttMove);
				if (flag == quiet_move || flag == double_pawn_push) storeKiller(ttMove, ply);

				unmakeMove(ttMove, c, ply);
				transpositionTable[positionKey % TT_SIZE] = { positionKey, bestValue, depthLeft, bestMove, TT_BETA };
				return { bestMove, score };
			}
		}

		unmakeMove(ttMove, c, ply);
	}

	// Search rest of moves
	for (int i = 0; i < moveCountStack[ply]; i++)
	{
		Move move = moveStack[ply][i];
		if (move == ttMove) continue;

		int flag = getFlag(move);
		bool isQuiet = flag == quiet_move || flag == double_pawn_push;

		makeMove(move, c, ply);
		//printMainboard();
		if (!isKingInCheck(c))
		{
			hasLegalMoves = true; // found legal move

			// Late move depth reduction
			bool reduceDepth = movesSearched >= 3 && isQuiet && depthLeft >= 3 && !wasInCheck &&
				move != killerMoves[ply][0] && move != killerMoves[ply][1] && !isKingInCheck(opponent);
			++movesSearched;

			SearchResult result = !reduceDepth
				? negaMax(opponent, -beta, -alpha, depthLeft - 1, ply + 1)
				: negaMax(opponent, -alpha - 1, -alpha, depthLeft - 2, ply + 1);

			if (stopSearch)
			{
				unmakeMove(move, c, ply);
				return { 0, 0 };
			}
			int score = -result.score;
			if (reduceDepth && score > alpha)
			{
				// reduced depth wrongfully, search move properly
				result = negaMax(opponent, -beta, -alpha, depthLeft - 1, ply + 1);
				if (stopSearch)
				{
					unmakeMove(move, c, ply);
					return { 0, 0 };
				}
				score = -result.score;

			}
			if (score > bestValue)
			{
				bestValue = score;
				bestMove = move;
				if (score > alpha)
				{
					alpha = score;
				}
			}
			if (score >= beta)
			{
				if (isQuiet) storeKiller(move, ply);

				unmakeMove(move, c, ply);
				transpositionTable[positionKey % TT_SIZE] = { positionKey, bestValue, depthLeft, bestMove, TT_BETA };
				return { bestMove, score };
			}
		}
		unmakeMove(move, c, ply);
		//printMainboard();
	}

	if (!hasLegalMoves)
	{
		if (wasInCheck) return { 0, checkmateScore + ply }; // Checkmate
		else return { 0, 0 }; // Stalemate
	}

	uint8_t ttFlag;
	if (bestValue <= originalAlpha)
	{
		ttFlag = TT_ALPHA;
	}
	else if (bestValue >= beta)
	{
		ttFlag = TT_BETA;
	}
	else
	{
		ttFlag = TT_EXACT;
	}
	transpositionTable[positionKey % TT_SIZE] = { positionKey, bestValue, depthLeft, bestMove, ttFlag };

	return { bestMove, bestValue };
}

SearchResult iterativeDeepening(Color c, int ms, int maxDepth = MAX_DEPTH - 1)
{
	killerMoves.fill({});
	stopSearch = false;
	nodes = 0;
	deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(ms);

	SearchResult best{ 0, 0 };
	for (int d = 1; d <= maxDepth; d++)
	{
		SearchResult result = negaMax(c, minScore, maxScore, d, 0);
		if (stopSearch) break;
		best = result;
	}
	return best;
}

bool isGameOver(Color sideToMove)
{
	std::array<Move, MAX_MOVES> moveList;
	int moveCount;
	getPseudoLegalMoves(sideToMove, moveList, moveCount);

	bool hasLegalMove = false;

	for (int i = 0; i < moveCount; i++)
	{
		makeMove(moveList[i], sideToMove, 0);

		if (!isKingInCheck(sideToMove))
		{
			// Found a legal move
			hasLegalMove = true;
			unmakeMove(moveList[i], sideToMove, 0);
			break;  // no need to check more
		}

		unmakeMove(moveList[i], sideToMove, 0);
	}


	if (!hasLegalMove)
	{
		if (isKingInCheck(sideToMove))
		{
			std::cout << "Checkmate. " << ((sideToMove == white) ? "Black" : "White") << " wins." << '\n';
		}
		else
		{
			std::cout << "Stalemate. Game is a draw." << '\n';
		}
		return true;  // Game over
	}

	return false;  // Game continues
}

void gameLoop()
{
	// THIS LOOP DOESNT WORK

	initializeAllBoards();
	positionKey = computePositionKey();
	printMainboard();

	while (true)
	{
		if (isGameOver(white)) break;
		if (isGameOver(black)) break;

		/*int from{ 0 };
		int to{ 0 };
		int flag{ 0 };

		std::string fromString{ "" };
		std::string toString{ "" };
		std::string flagString{ "" };*/

		std::cout << "White's turn" << '\n';
		SearchResult resultWhite = negaMax(white, minScore, maxScore, depth, 0);
		makeMove(resultWhite.move, white, 0);
		printMainboard();
		std::cout << "Evaluation: " << std::fixed << std::setprecision(1) << (resultWhite.score / 100.0) << '\n';


		/*std::cout << "Enter the square of the piece you want to move (lowercase)" << '\n';
		std::cin >> fromString;
		from = stringToSquare(fromString);

		std::cout << "Enter the desired destination (lowercase, must be legal move)" << '\n';
		std::cin >> toString;
		to = stringToSquare(toString);

		std::cout << "Enter the INDEX (1-14) of the move type" << '\n';
		std::cout << "Flag list: " << "quiet_move, double_pawn_push, king_side_castle, queen_side_castle, capture, en_passant_capture, " << '\n' << "knight_promotion, bishop_promotion, rook_promotion, queen_promotion, knight_promo_capture, bishop_promo_capture, rook_promo_capture, queen_promo_capture";
		std::cout << '\n';
		std::cin >> flag;
		flag--;*/

		/*makeMove(encodeMove(from, to, flag), black, 0);
		printMainboard();*/

		std::cout << "Black's turn" << '\n';
		SearchResult resultBlack = negaMax(black, minScore, maxScore, depth, 0);
		makeMove(resultBlack.move, black, 0);
		printMainboard();
		std::cout << "Evaluation: " << std::fixed << std::setprecision(1) << (-resultBlack.score / 100.0) << '\n'; // negate score
	}
}

void uciLoop()
{
	std::string line;

	while (std::getline(std::cin, line))
	{
		std::istringstream iss(line);
		std::string token;
		iss >> token;

		// UCI initialization
		if (token == "uci")
		{
			std::cout << "id name ap_engine" << "\n";
			std::cout << "id author ThanasisPantelakis" << "\n";
			std::cout << "uciok" << "\n";
		}

		// Ready check
		else if (token == "isready")
		{
			std::cout << "readyok" << "\n";
		}

		// New game
		else if (token == "ucinewgame")
		{
			initializeAllBoards();
			currentSideToMove = white;
			whiteMoveLog.clear();
			blackMoveLog.clear();
			keyHistory.clear();
			whiteKingSideCastlingRights = true;
			whiteQueenSideCastlingRights = true;
			blackKingSideCastlingRights = true;
			blackQueenSideCastlingRights = true;
			plyCounter = 0;
			positionKey = computePositionKey();
		}

		// Set position
		else if (token == "position")
		{
			std::string posType;
			iss >> posType;

			if (posType == "startpos")
			{
				initializeAllBoards();
				currentSideToMove = white;
				whiteMoveLog.clear();
				blackMoveLog.clear();
				keyHistory.clear();
				whiteKingSideCastlingRights = true;
				whiteQueenSideCastlingRights = true;
				blackKingSideCastlingRights = true;
				blackQueenSideCastlingRights = true;
				plyCounter = 0;
				positionKey = computePositionKey();

				// Check for moves
				std::string movesToken;
				if (iss >> movesToken && movesToken == "moves")
				{
					std::string moveStr;
					while (iss >> moveStr)
					{
						// Parse move
						int from = stringToSquare(moveStr.substr(0, 2));
						int to = stringToSquare(moveStr.substr(2, 2));

						// Generate moves and find the matching one
						std::array<Move, MAX_MOVES> moveList;
						int moveCount;
						getPseudoLegalMoves(currentSideToMove, moveList, moveCount);

						for (int i = 0; i < moveCount; i++)
						{
							if (getFrom(moveList[i]) == from && getTo(moveList[i]) == to)
							{
								// Check for promotion
								if (moveStr.length() == 5)
								{
									char promoChar = moveStr[4];
									int flag = getFlag(moveList[i]);

									// Match promotion type
									if (promoChar == 'q' && (flag != queen_promotion && flag != queen_promo_capture)) continue;
									if (promoChar == 'r' && (flag != rook_promotion && flag != rook_promo_capture)) continue;
									if (promoChar == 'b' && (flag != bishop_promotion && flag != bishop_promo_capture)) continue;
									if (promoChar == 'n' && (flag != knight_promotion && flag != knight_promo_capture)) continue;
								}

								makeMove(moveList[i], currentSideToMove, plyCounter);
								currentSideToMove = (currentSideToMove == white) ? black : white;
								break;
							}
						}
					}
				}
			}
		}

		// Search for best move
		else if (token == "go")
		{
			int wTime = 0, bTime = 0, wInc = 0, bInc = 0, moveTime = 0;

			std::string option;
			while (iss >> option)
			{
				if (option == "wtime") iss >> wTime;
				else if (option == "btime") iss >> bTime;
				else if (option == "winc") iss >> wInc;
				else if (option == "binc") iss >> bInc;
				else if (option == "movetime") iss >> moveTime;
			}

			int timeLeft = (currentSideToMove == white) ? wTime : bTime;
			int increment = (currentSideToMove == white) ? wInc : bInc;

			int ms = 5000; // fallback
			int d = MAX_DEPTH - 1;
			if (moveTime > 0) ms = moveTime - 50; // -50 ms safety margin
			else if (timeLeft > 0) ms = std::min(timeLeft / estimatedMovesRemaining +
				increment / 2, timeLeft / 2); // cap to prevent a big inc from using all the time left
			else
			{
				// No clock, think until depth specified is reached
				ms = 1000000;
				d = depth;
			}
			ms = std::max(ms, 10); // safeguard

			Move move = 0;
			auto it = openingBook.find(positionKey);
			if (it != openingBook.end())
			{
				static std::mt19937 rng(std::random_device{}());
				move = it->second[rng() % it->second.size()];
			}
			else
			{
				SearchResult result = iterativeDeepening(currentSideToMove, ms, d);
				move = result.move;
			}

			if (move == 0)
			{
				std::cout << "bestmove (none)" << "\n";
				continue;
			}

			// Format move
			std::string moveStr = squareToString(getFrom(move)) + squareToString(getTo(move));

			// Add promotion piece if needed
			int flag = getFlag(move);
			if (flag >= knight_promotion && flag <= queen_promo_capture)
			{
				if (flag == queen_promotion || flag == queen_promo_capture) moveStr += "q";
				else if (flag == rook_promotion || flag == rook_promo_capture) moveStr += "r";
				else if (flag == bishop_promotion || flag == bishop_promo_capture) moveStr += "b";
				else if (flag == knight_promotion || flag == knight_promo_capture) moveStr += "n";
			}

			std::cout << "bestmove " << moveStr << "\n";
		}

		// Quit
		else if (token == "quit")
		{
			break;
		}
	}
}

long long perft(Color c, int depthLeft, int ply)
{
	if (depthLeft == 0) return 1;

	std::array<Move, MAX_MOVES> moves;
	int moveCount = 0;

	getPseudoLegalMoves(c, moves, moveCount);
	long long count = 0;
	for (int i = 0; i < moveCount; i++)
	{
		makeMove(moves[i], c, ply);
		if (!isKingInCheck(c)) count += perft((c == white) ? black : white, depthLeft - 1, ply + 1);
		unmakeMove(moves[i], c, ply);
	}
	return count;
}

// Only covers generating, making and unmaking moves
void speedAndPerfTest()
{
	double bestTime = DBL_MAX;
	long long nodes = 0;

	for (int run = 0; run < 5; run++)
	{
		std::cout << "Starting test run " << run + 1 << "...\n";
		auto start = std::chrono::steady_clock::now();
		nodes = perft(white, testDepth, 0);
		auto total = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
		bestTime = std::min(bestTime, total);
	}

	std::cout << std::format("Nodes: {}\nBest Time: {:.3f}s\n{:.3f} million nodes per second\n",
		nodes, bestTime, nodes / bestTime / 1e6); // 1m
}

int main()
{
	initializeZobrist();
	initializeSquareMasks();
	loadOpeningBook();
	initializeAllBoards();
	positionKey = computePositionKey();
	init_tables();

	//speedAndPerfTest();
	uciLoop();

	return 0;
}
